import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import test from "node:test";

const canonicalUrl =
  "https://chertogi-razuma-research.kernelpanic888.chatgpt.site/";

async function loadWorker() {
  const workerUrl = new URL("../dist/server/index.js", import.meta.url);
  workerUrl.searchParams.set(
    "test",
    `${process.pid}-${Date.now()}-${Math.random()}`,
  );
  return (await import(workerUrl.href)).default;
}

function environment(publicHtml) {
  return {
    ASSETS: {
      fetch: async (request) => {
        const url = new URL(request.url);
        return url.pathname === "/_canonical/page.dat"
          ? new Response(publicHtml, {
              status: 200,
              headers: { "content-type": "text/html" },
            })
          : new Response("Not found", { status: 404 });
      },
    },
  };
}

const context = { waitUntil() {}, passThroughOnException() {} };

test("serves one indexable canonical research map at the root", async () => {
  const [worker, publicHtml] = await Promise.all([
    loadWorker(),
    readFile(new URL("../public/index.html", import.meta.url), "utf8"),
  ]);
  const response = await worker.fetch(
    new Request("http://localhost/", {
      headers: { accept: "text/html" },
      redirect: "manual",
    }),
    environment(publicHtml),
    context,
  );
  assert.equal(response.status, 200);
  assert.match(
    await response.text(),
    /Why is there something rather than nothing\?/,
  );
  assert.equal(
    response.headers.get("x-robots-tag"),
    "index, follow, max-image-preview:large",
  );
  assert.equal(
    response.headers.get("link"),
    `<${canonicalUrl}>; rel="canonical"`,
  );
});

test("redirects the duplicate index path to the canonical root", async () => {
  const [worker, publicHtml] = await Promise.all([
    loadWorker(),
    readFile(new URL("../public/index.html", import.meta.url), "utf8"),
  ]);
  const response = await worker.fetch(
    new Request("http://localhost/index.html", {
      headers: { accept: "text/html" },
      redirect: "manual",
    }),
    environment(publicHtml),
    context,
  );
  assert.equal(response.status, 308);
  assert.equal(response.headers.get("location"), "/");
});

test("keeps the complete corpus and its discovery metadata", async () => {
  const [publicHtml, boundaryReader, layout, route] = await Promise.all([
    readFile(new URL("../public/index.html", import.meta.url), "utf8"),
    readFile(
      new URL("../public/readers/boundary-of-self/index.html", import.meta.url),
      "utf8",
    ),
    readFile(new URL("../app/layout.tsx", import.meta.url), "utf8"),
    readFile(new URL("../app/route.ts", import.meta.url), "utf8"),
  ]);
  assert.match(publicHtml, /<html[^>]*\blang=["']en["']/i);
  assert.match(publicHtml, /rel="canonical"/);
  assert.match(publicHtml, /application\/ld\+json/);
  assert.match(boundaryReader, /if-bs-f8c31a-rational-parameter-grid/);
  assert.match(boundaryReader, /EXECUTABLE PARAMETER REFINEMENT EXISTS/);
  assert.doesNotMatch(
    publicHtml,
    /Your site is taking shape|Building your site|codex-preview/,
  );
  assert.match(layout, /metadataBase: new URL\(canonicalUrl\)/);
  assert.match(route, /rel="canonical"/);
});

test("orders all homepage reader banners by their latest update", async () => {
  const home = await readFile(
    new URL("../public/index.html", import.meta.url),
    "utf8",
  );
  const banners = [
    ...home.matchAll(/<aside\s+data-banner="([^"]+)"[\s\S]*?<\/aside\s*>/g),
  ].map((match) => ({
    name: match[1],
    updated: match[0].match(/data-updated="(\d{4}-\d{2}-\d{2})"/)?.[1] ?? null,
  }));
  assert.equal(banners.length, 34);
  assert.ok(
    banners.every((banner) => banner.updated),
    "each reader banner has a chronology date",
  );
  const dates = banners.map((banner) => banner.updated);
  assert.deepEqual(
    dates,
    [...dates].sort((a, b) => b.localeCompare(a)),
  );
  assert.equal(banners[0].name, "stability-without-return");
  assert.equal(banners[1].name, "mathematical-blackboard");
  assert.equal(banners[2].name, "planck-touch");
  assert.equal(banners[3].name, "string-and-spiral");
  assert.equal(banners[4].name, "metaphysics-first-distinction");
  assert.equal(banners[5].name, "hodge-progress");
  assert.deepEqual(
    banners.slice(23, 26).map((banner) => banner.name),
    ["market", "invariant-transport-closure", "spinor"],
  );
  assert.deepEqual(
    banners.slice(-5).map((banner) => banner.name),
    [
      "methodology-of-thought",
      "digital-life-passport",
      "digital-life-realization",
      "digital-life-growth",
      "intellectual-digital-life-architecture",
    ],
  );
  assert.match(home, /const\s+READER_BATCH_SIZE\s*=\s*5/);
  assert.match(home, /id="reader-prev"/);
  assert.match(home, /id="reader-next"/);
});

test("publishes ITC-01 as a canonical but individually voiced interactive chamber", async () => {
  const [home, reader, registry, publications] = await Promise.all([
    readFile(new URL("../public/index.html", import.meta.url), "utf8"),
    readFile(
      new URL(
        "../public/readers/invariant-transport-closure/index.html",
        import.meta.url,
      ),
      "utf8",
    ),
    readFile(
      new URL("../public/corpus/interfaces.json", import.meta.url),
      "utf8",
    ),
    readFile(
      new URL("../public/publications/records.json", import.meta.url),
      "utf8",
    ),
  ]);
  assert.match(home, /readers\/invariant-transport-closure\/index\.html/);
  assert.match(reader, /distinction → transition → trace → return/);
  assert.match(reader, /ITC-01 · formal bridge/);
  assert.match(reader, /τγ\(I\(C₀\)\) = I\(C₀\)/);
  assert.match(reader, /return of a chosen invariant ⇒ τγ\s+= id/);
  assert.match(reader, /corpus-interface\/index\.html/);
  const corpusRecord = JSON.parse(registry).readers.find(
    (item) => item.id === "ITC-01",
  );
  const publicationRecord = JSON.parse(publications).records.find(
    (item) => item.id === "ITC-01-RC",
  );
  assert.equal(corpusRecord.status, "linked");
  assert.match(
    corpusRecord.formalUrls[0],
    /blob\/74a2a806a229830c668e66be233de2fda7bfc944\//,
  );
  assert.equal(publicationRecord.status, "release-candidate");
  assert.equal(publicationRecord.doi, null);
  assert.equal(publicationRecord.releaseTag, null);
});

test("SWOR-01 reader routes serve bilingual HTML explicitly", async () => {
  const [ru, en, ruRoute, enRoute] = await Promise.all([
    readFile(new URL("../public/readers/stability-without-return/index.html", import.meta.url), "utf8"),
    readFile(new URL("../public/readers/stability-without-return/en/index.html", import.meta.url), "utf8"),
    readFile(new URL("../app/readers/stability-without-return/route.ts", import.meta.url), "utf8"),
    readFile(new URL("../app/readers/stability-without-return/en/route.ts", import.meta.url), "utf8"),
  ]);
  assert.match(ru, /Устойчивость без возвращения/);
  assert.match(en, /Stability Without Return/);
  assert.match(ru, /id="experiment"/);
  assert.match(en, /id="experiment"/);
  assert.match(ruRoute, /export function GET/);
  assert.match(enRoute, /export function GET/);
  assert.match(ruRoute, /x-reader-release/);
  assert.match(enRoute, /x-reader-release/);
});
