/**
 * The Content-Security-Policy, written into every page when the build is
 * done (stack specification §4.3, with website/README.md §5.2).
 *
 * GitHub Pages sends no headers of a site's choosing, so each page carries
 * its policy in a `<meta http-equiv="Content-Security-Policy">`, placed
 * right after `<meta charset>`, before anything the policy governs. The
 * policy allows inline code only by hash: every executable inline <script>
 * and every inline <style> of the page is hashed (SHA-256, base64) into its
 * own policy. A page without `<meta charset="utf-8">` fails the build.
 *
 * public/_headers is still filled, for a host that reads it: the
 * placeholders $INLINE_SCRIPT_HASHES and $INLINE_STYLE_HASHES become the
 * hashes of every page, and every rule's path gets the base path. Only a
 * header can carry `frame-ancestors`; a <meta> policy cannot.
 *
 * The `website-csp` flake check recomputes everything independently, in
 * Python (modules/website/_checks/csp.py).
 */
import { createHash } from "node:crypto";
import { readdir, readFile, writeFile } from "node:fs/promises";
import type { AstroIntegration } from "astro";

export const SCRIPT_PLACEHOLDER = "$INLINE_SCRIPT_HASHES";
export const STYLE_PLACEHOLDER = "$INLINE_STYLE_HASHES";

/** Hosts that read _headers read at most 2,000 characters a line. */
export const MAX_LINE = 2000;

/** The policy of every page, but for the hashes. */
export function pagePolicy(scripts: Iterable<string>, styles: Iterable<string>): string {
  return [
    "default-src 'none'",
    `script-src 'self'${sources(scripts)}`,
    `style-src 'self'${sources(styles)}`,
    "img-src 'self'",
    "font-src 'self'",
    "connect-src 'self'",
    "manifest-src 'self'",
    "base-uri 'none'",
    "form-action 'none'",
  ].join("; ");
}

export function sha256(text: string): string {
  return `sha256-${createHash("sha256").update(text, "utf8").digest("base64")}`;
}

/** Hashes as CSP sources, each quoted, sorted, once, with a leading space. */
function sources(hashes: Iterable<string>): string {
  return [...new Set(hashes)]
    .sort()
    .map((hash) => ` '${hash}'`)
    .join("");
}

/** Script types a browser runs; any other type is a data block. */
const EXECUTABLE = new Set(["", "module", "text/javascript", "application/javascript"]);

/** The hashes of a page's executable inline scripts and inline styles. */
export function inlineCode(html: string): { scripts: string[]; styles: string[] } {
  const scripts: string[] = [];
  const styles: string[] = [];
  for (const m of html.matchAll(/<script\b([^>]*)>([\s\S]*?)<\/script>/gi)) {
    const attrs = m[1] ?? "";
    const body = m[2] ?? "";
    if (/\bsrc\s*=/i.test(attrs) || body === "") continue;
    const type = /\btype\s*=\s*["']?([^"'\s>]*)/i.exec(attrs)?.[1]?.toLowerCase() ?? "";
    if (EXECUTABLE.has(type)) scripts.push(sha256(body));
  }
  for (const m of html.matchAll(/<style\b[^>]*>([\s\S]*?)<\/style>/gi)) {
    if (m[1]) styles.push(sha256(m[1]));
  }
  return { scripts, styles };
}

const CHARSET = /<meta charset="?utf-8"?\s*\/?>/i;

/** A page with its policy <meta> after its <meta charset>. */
export function withPolicy(html: string, where: string): string {
  if (/http-equiv="?content-security-policy/i.test(html)) {
    throw new Error(`${where}: already has a policy <meta>`);
  }
  const charset = CHARSET.exec(html);
  if (!charset) throw new Error(`${where}: no <meta charset="utf-8">, after which the policy goes`);
  const { scripts, styles } = inlineCode(html);
  const meta = `<meta http-equiv="Content-Security-Policy" content="${pagePolicy(scripts, styles)}">`;
  const at = charset.index + charset[0].length;
  return html.slice(0, at) + meta + html.slice(at);
}

/** _headers with each rule's path pattern under `base`: `/*` becomes `/base/*`. */
export function rebase(headers: string, base: string): string {
  const prefix = base.endsWith("/") ? base : `${base}/`;
  return headers
    .split("\n")
    .map((line) => (line.startsWith("/") ? `${prefix}${line.slice(1)}` : line))
    .join("\n");
}

/** _headers with the placeholders filled. */
export function fillHeaders(
  headers: string,
  scripts: Iterable<string>,
  styles: Iterable<string>,
): string {
  const placeholder = (name: string) => new RegExp(`\\s*${name.replace("$", "\\$")}`, "g");
  const seen = { script: false, style: false };
  const filled = headers.split("\n").map((line) => {
    if (!/^\s+Content-Security-Policy\s*:/i.test(line)) return line;
    seen.script ||= line.includes(SCRIPT_PLACEHOLDER);
    seen.style ||= line.includes(STYLE_PLACEHOLDER);
    return line
      .replace(placeholder(SCRIPT_PLACEHOLDER), sources(scripts))
      .replace(placeholder(STYLE_PLACEHOLDER), sources(styles));
  });
  if (!seen.script)
    throw new Error(`_headers: no Content-Security-Policy line holds ${SCRIPT_PLACEHOLDER}`);
  if (!seen.style)
    throw new Error(`_headers: no Content-Security-Policy line holds ${STYLE_PLACEHOLDER}`);
  filled.forEach((line, i) => {
    if (line.length > MAX_LINE) {
      throw new Error(
        `_headers line ${i + 1} is ${line.length} characters; hosts read ${MAX_LINE}`,
      );
    }
  });
  return filled.join("\n");
}

export function cspHashes(): AstroIntegration {
  let base = "/";
  return {
    name: "csp-hashes",
    hooks: {
      "astro:config:done": ({ config }) => {
        base = config.base;
      },
      "astro:build:done": async ({ dir, logger }) => {
        const scripts = new Set<string>();
        const styles = new Set<string>();
        const files = (await readdir(dir, { recursive: true })).filter((f) =>
          /\.(html|svg)$/.test(f),
        );
        for (const file of files) {
          const url = new URL(file, dir);
          const content = await readFile(url, "utf8");
          const found = inlineCode(content);
          for (const hash of found.scripts) scripts.add(hash);
          for (const hash of found.styles) styles.add(hash);
          if (file.endsWith(".html")) await writeFile(url, withPolicy(content, file));
        }
        const headers = new URL("_headers", dir);
        await writeFile(
          headers,
          rebase(fillHeaders(await readFile(headers, "utf8"), scripts, styles), base),
        );
        logger.info(
          `a policy <meta> in every page; ${scripts.size} inline scripts and ${styles.size} inline styles allowed by hash`,
        );
      },
    },
  };
}
