// Unit tests: plain TypeScript next to the code it tests (src/**/*.test.ts),
// in Node, against the fixtures in src/lib/__fixtures__/ and the
// repository's files at .cache/repo.
import { defineConfig } from "vitest/config";

export default defineConfig({
  test: {
    include: ["src/**/*.test.ts"],
  },
});
