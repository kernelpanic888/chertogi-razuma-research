const fs = require("fs"),
  vm = require("vm"),
  assert = require("assert");
const html = fs.readFileSync(
  "public/readers/mathematical-blackboard/" + (process.argv[2] || "index.html"),
  "utf8",
);
const script = html.match(/<script>([\s\S]*?)<\/script>/)[1];
let frames = [],
  elements = {},
  lines = 0;
function el() {
  return {
    textContent: "",
    dataset: {},
    children: [],
    handlers: {},
    style: {},
    append(...x) {
      this.children.push(...x);
    },
    replaceChildren() {
      this.children = [];
    },
    setAttribute() {},
    addEventListener(k, f) {
      this.handlers[k] = f;
    },
    getBoundingClientRect() {
      return { width: 900, height: 570, left: 0, top: 0 };
    },
    focus() {},
    setPointerCapture() {},
    getContext() {
      return context;
    },
  };
}
const context = new Proxy(
  {
    measureText(t) {
      return { width: t.length * 8 };
    },
    createImageData(w, h) {
      return { data: new Uint8ClampedArray(w * h * 4) };
    },
    stroke() {
      lines++;
    },
  },
  {
    get(t, k) {
      return t[k] || (() => {});
    },
  },
);
const document = {
  hidden: false,
  querySelector(s) {
    return (elements[s] ??= el());
  },
  querySelectorAll() {
    return elements["#tabs"]?.children || [];
  },
  createElement() {
    return el();
  },
};
const sandbox = {
  document,
  window: {},
  devicePixelRatio: 1,
  ResizeObserver: class {
    observe() {}
  },
  requestAnimationFrame: (f) => frames.push(f),
  console,
  Math,
  Uint8ClampedArray,
};
vm.createContext(sandbox);
vm.runInContext(script, sandbox);
let board = sandbox.window.mathBoard,
  checks = [];
for (let id of Object.keys(board.models)) {
  board.select(id);
  let frame = frames.pop();
  frames = [];
  frame(16);
  assert(elements["#title"].textContent);
  assert.equal(elements["#reading-steps"].children.length, 3);
  assert(elements["#board-link"].textContent.length > 40);
  checks.push(id + " render PASS");
  for (let input of elements["#controls"].children.filter(
    (e) => e.type === "range",
  )) {
    for (let value of [input.min, input.max]) {
      input.value = value;
      input.handlers.input();
      let f = frames.pop();
      frames = [];
      f(32);
    }
  }
}
for (let n of [2, 3, 4, 5]) {
  for (let a of [0, 0.55, Math.PI / 4, Math.PI / 2, 6.28])
    for (let b of [0, 0.4, Math.PI / 4, Math.PI / 2, 6.28]) {
      let g = board.cubeGeometry(n, a, b);
      assert.equal(g.v.length, 2 ** n);
      assert.equal(g.e.length, n * 2 ** (n - 1));
      assert(g.v.every((v) => v.length === 3 && v.every(Number.isFinite)));
      let degrees = Array(2 ** n).fill(0);
      for (let [i, j] of g.e) {
        degrees[i]++;
        degrees[j]++;
        assert.equal(g.raw[i].filter((v, k) => v !== g.raw[j][k]).length, 1);
      }
      assert(degrees.every((d) => d === n));
    }
}
board.select("cube");
for (let n of [2, 3, 4, 5]) {
  let slider = elements["#controls"].children.find((e) => e.id === "d");
  slider.value = n;
  slider.handlers.input();
  assert.equal(elements["#a"].disabled, n < 4);
  assert.equal(elements["#b"].disabled, n < 5);
  let f = frames.pop();
  frames = [];
  f(40);
  assert(elements["#readout"].textContent.includes(String(n * 2 ** (n - 1))));
}

assert.equal(board.escape(0, 0, 120), 120);
assert.equal(board.escape(-1, 0, 120), 120);
assert(board.escape(2, 2, 120) < 5);
assert.equal(board.graphGeometry(12, 2.5).e.length, 66);
assert.equal(board.graphGeometry(12, 0).e.length, 0);
board.select("torus");
elements["#view"].handlers.keydown({ key: "ArrowRight", preventDefault() {} });
assert(board.getState().ry > 0.65);
elements["#play"].onclick();
let f = frames.pop();
frames = [];
f(100);
assert(board.getState().time > 0);
elements["#reset"].onclick();
assert.equal(board.getState().time, 0);
assert(!/<script[^>]+src=|<link[^>]+stylesheet|fetch\(/.test(html));
assert(lines > 10000);
checks.push(
  "Dimensions 2–5: 4/4, 8/12, 16/32, 32/80; degree n; finite projections across 25 angle pairs PASS",
  "Dimension selector and inactive angle controls PASS",
  "Mandelbrot reference orbits PASS",
  "Graph threshold extremes PASS",
  "All parameter endpoints PASS",
  "Keyboard, animation, reset PASS",
  "Offline dependencies PASS",
);
const result = {
  date: "2026-12-01",
  language: process.argv[2] === "en.html" ? "en" : "ru",
  checks,
  segmentsDrawn: lines,
  limitation:
    "DOM/Canvas mock execution; visual browser verification blocked by local file URL policy.",
};
console.log(JSON.stringify(result, null, 2));
