/**
 * Where the site reads from, outside its own directory:
 *   - the repository: the README, the bibliography and the Lean sources, at
 *     .cache/repo (the dev shell links the working tree there, the nix build
 *     exactly those files; modules/website/site.nix);
 *   - the API documentation that doc-gen4 writes, at .cache/lean-docs (the
 *     shell links ../.lake/build/doc when it exists), or at LEAN_DOCS_DIR.
 *
 * REPO_DIR overrides the first, for tests.
 */
import { existsSync, readFileSync } from "node:fs";
import { join } from "node:path";

export const REPO_DIR = process.env["REPO_DIR"] ?? join(process.cwd(), ".cache", "repo");

export const LEAN_DOCS_DIR =
  process.env["LEAN_DOCS_DIR"] ?? join(process.cwd(), ".cache", "lean-docs");

/** Whether a build must find the API docs and every name it is asked for
 * (CI sets REQUIRE_LEAN_DOCS=1). */
export const REQUIRE_LEAN_DOCS = process.env["REQUIRE_LEAN_DOCS"] === "1";

/** The site's GitHub repository, for links to source lines. */
export const GITHUB = "https://github.com/flgrubm/revmat";

export function repoPath(path: string): string {
  return join(REPO_DIR, path);
}

export function repoHas(path: string): boolean {
  return existsSync(repoPath(path));
}

export function readRepo(path: string): string {
  const full = repoPath(path);
  if (!existsSync(full)) {
    throw new Error(
      `${path}: not found under ${REPO_DIR} (the shell links the repository at website/.cache/repo)`,
    );
  }
  return readFileSync(full, "utf8");
}

/** A path from the site's root, under the base path: `/guide/` → `/revmat/guide/`. */
export function withBase(base: string, path: string): string {
  const b = base.endsWith("/") ? base : `${base}/`;
  return `${b}${path.replace(/^\//, "")}`;
}
