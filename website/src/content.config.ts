/**
 * The site's collections (Astro's content layer): the guide's pages and the
 * worked examples, Markdown files under src/content/ with the frontmatter
 * website/CONTENT.md describes. Astro reads the files and checks the
 * frontmatter; it does not render them (`deferRender`): the site's own
 * pipeline does (src/lib/markdown.ts), from `entry.body`.
 *
 * With SITE_FIXTURES=1 a third collection holds the test page in
 * src/lib/__fixtures__/, which exercises every feature of the pipeline and
 * is built at /fixtures/<slug>/. The site itself never has it.
 */
import { defineCollection } from "astro:content";
import { glob } from "astro/loaders";
import { z } from "astro/zod";
import { STRATA } from "./data/strata";

const SYSTEMS = STRATA.map((s) => s.name);

/** A band under an example's title (src/layouts/Place.astro). */
const place = z
  .strictObject({
    /** A system of the strata, by its name there (`ACA₀`), or … */
    system: z
      .string()
      .refine((s) => SYSTEMS.includes(s), { error: `one of ${SYSTEMS.join(", ")}` })
      .optional(),
    /** … an axiom that is none of them, as a formula. */
    axiom: z.string().min(1).optional(),
    /** What holds there, in a few words. */
    says: z.string().min(1),
    /** It is equivalent to the theorem of the page. */
    equivalent: z.boolean().default(false),
    /** The page's system or model lacks it. */
    open: z.boolean().default(false),
  })
  .refine((p) => (p.system === undefined) !== (p.axiom === undefined), {
    error: "either system or axiom",
  })
  .refine((p) => p.axiom === undefined || p.open, {
    error: "an axiom that is not a system has no colour: open: true",
  });

const page = z.object({
  /** The page's title; it may hold `$…$` formulas. */
  title: z.string().min(1),
  /** One sentence for the index pages. */
  summary: z.string().min(1),
  /** Its place in the reading order, from 1. */
  order: z.number().int().positive(),
  /** The heading it stands under on the section's index. Pages of one group
   * follow each other in the reading order. */
  group: z.string().min(1).optional(),
  /** The systems the page is about, the strongest first. */
  place: z.array(place).min(1).optional(),
});

const pages = (base: string) =>
  defineCollection({
    loader: glob({ pattern: "*.md", base, deferRender: true }),
    schema: page,
  });

export const collections = {
  guide: pages("src/content/guide"),
  examples: pages("src/content/examples"),
  ...(process.env["SITE_FIXTURES"] === "1"
    ? { fixtures: pages("src/lib/__fixtures__/guide") }
    : {}),
};
