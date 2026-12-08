import readerHtml from "../../../../public/readers/stability-without-return/en/index.html?raw";

export const dynamic = "force-static";

const canonicalUrl = "https://chertogi-razuma-research.kernelpanic888.chatgpt.site/readers/stability-without-return/en/";

export function GET() {
  return new Response(readerHtml, {
    headers: {
      "content-type": "text/html; charset=utf-8",
      "cache-control": "public, max-age=0, must-revalidate",
      "x-robots-tag": "index, follow, max-image-preview:large",
      "x-reader-release": "SWOR-01",
      link: `<${canonicalUrl}>; rel="canonical"`,
    },
  });
}
