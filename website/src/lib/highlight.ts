/**
 * Code highlighting at build time, with Shiki, and no inline style: each
 * token gets the class of its role (`tk-keyword`, `tk-comment`, …), which
 * src/styles/site.css colours for both schemes. Shiki's own HTML colours
 * every token with a `style` attribute, which the site's
 * Content-Security-Policy makes browsers ignore, so its tokens are read and
 * written out here instead.
 *
 * A role is chosen from a token's TextMate scopes, innermost first: the role
 * whose selector is the longest prefix of the scope, as a theme matches.
 * Lean is Shiki's `lean` grammar (lean4); sh, nix, toml and json are there
 * for the occasional block of the guide.
 */
import { createHighlighter, type Highlighter } from "shiki";

/** Roles, and the scopes that take them. */
const ROLES = {
  comment: ["comment", "punctuation.definition.comment"],
  doc: ["comment.block.documentation"],
  string: ["string", "constant.character", "punctuation.definition.string"],
  constant: ["constant.numeric", "constant.language", "support.constant"],
  keyword: [
    "keyword",
    "storage.type",
    "storage.modifier",
    "keyword.control",
    "keyword.other",
    "variable.language",
  ],
  operator: ["keyword.operator"],
  name: ["entity.name.function", "entity.name.type", "entity.name"],
  attribute: ["meta.attribute", "entity.other.attribute-name"],
} as const;

export type Role = keyof typeof ROLES;

export const LANGUAGES = ["lean", "shellscript", "nix", "toml", "json"] as const;

const ALIASES: Record<string, string> = {
  lean: "lean",
  lean4: "lean",
  sh: "shellscript",
  shell: "shellscript",
  bash: "shellscript",
  console: "shellscript",
  nix: "nix",
  toml: "toml",
  json: "json",
};

let highlighter: Promise<Highlighter> | undefined;

function get(): Promise<Highlighter> {
  highlighter ??= createHighlighter({ themes: ["min-light"], langs: [...LANGUAGES] });
  return highlighter;
}

export function escapeHtml(text: string): string {
  return text
    .replaceAll("&", "&amp;")
    .replaceAll("<", "&lt;")
    .replaceAll(">", "&gt;")
    .replaceAll('"', "&quot;");
}

export interface Token {
  content: string;
  role?: Role;
}

/** A token's role from its scopes, innermost first. */
export function roleOfScopes(scopes: readonly string[]): Role | undefined {
  for (let i = scopes.length - 1; i >= 0; i--) {
    const scope = (scopes[i] ?? "").split(" ")[0] ?? "";
    let best: { role: Role; length: number } | undefined;
    for (const [role, selectors] of Object.entries(ROLES) as [Role, readonly string[]][]) {
      for (const sel of selectors) {
        if ((scope === sel || scope.startsWith(`${sel}.`)) && sel.length > (best?.length ?? 0)) {
          best = { role, length: sel.length };
        }
      }
    }
    if (best) return best.role;
  }
  return undefined;
}

/** Neighbouring tokens of one role, as one. */
function merge(tokens: Token[]): Token[] {
  const out: Token[] = [];
  for (const t of tokens) {
    const last = out.at(-1);
    if (last && last.role === t.role) last.content += t.content;
    else out.push({ ...t });
  }
  return out;
}

/** The code as lines of tokens, each with its role. An unknown language is
 * plain text. */
export async function tokenize(code: string, lang: string): Promise<Token[][]> {
  const h = await get();
  const grammar = ALIASES[lang.toLowerCase()];
  const text = code.replace(/\n$/, "");
  if (!grammar) return text.split("\n").map((line) => [{ content: line }]);
  const { tokens } = h.codeToTokens(text, {
    lang: grammar as "lean",
    theme: "min-light",
    includeExplanation: "scopeName",
  });
  return tokens.map((line) =>
    merge(
      line.flatMap((t) =>
        (t.explanation ?? [{ content: t.content, scopes: [] }]).map((e) => {
          const role = roleOfScopes(e.scopes.map((x) => x.scopeName));
          return role ? { content: e.content, role } : { content: e.content };
        }),
      ),
    ),
  );
}

/** Tokens as HTML: a <pre class="code">, one span per line. The <pre>
 * scrolls sideways, so it takes focus, for the keyboard to scroll it. */
export function render(lines: Token[][], lang: string, className?: string): string {
  const body = lines
    .map((tokens) => {
      const inner = tokens
        .map((t) =>
          t.role
            ? `<span class="tk-${t.role}">${escapeHtml(t.content)}</span>`
            : escapeHtml(t.content),
        )
        .join("");
      return `<span class="line">${inner}</span>`;
    })
    .join("\n");
  const cls = className ? `code ${className}` : "code";
  return `<pre class="${cls}" data-lang="${escapeHtml(lang)}" tabindex="0"><code>${body}</code></pre>`;
}

/** The code as highlighted HTML. */
export async function highlight(code: string, lang: string, className?: string): Promise<string> {
  return render(await tokenize(code, lang), lang, className);
}
