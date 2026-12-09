export const meta = {
  name: 'panel',
  description:
    'Run large pieces of writing through the researcher–communicator panel (CLAUDE.md, "The panel")',
  whenToUse:
    'A large, self-contained change, such as website pages or a rewrite of the tutorial; several pieces with disjoint files run in parallel. Everyday changes follow the panel by hand instead.',
  phases: [
    { title: 'Research', detail: 'the researcher makes a content change' },
    { title: 'Communicate', detail: 'the communicator revises the explanatory text' },
    { title: 'Comment', detail: 'the researcher comments on the communicator’s work' },
    { title: 'Fix', detail: 'the communicator applies criticism the session judged valid' },
  ],
}

// args: one piece or an array of pieces. A piece is
//   { task, paths, kind?, hard?, criticisms? }
// task:        what to do, in the author's words plus what the session knows
// paths:       the files or directories the piece may touch, relative to the
//              repository root; no two pieces may overlap
// kind:        'content' (default) or 'presentation'
// hard:        true if the piece needs the hardest reasoning (a design
//              decision about the definitions, a delicate proof idea): the researcher gives
//              that argument to a Fable 5.2 agent at `high`
// criticisms:  given only on a second run: the researcher's criticisms that
//              the session judged valid; the run then only fixes them
//
// The workflow commits nothing. It returns, per piece, what each role did,
// the researcher's comment, and the edits needed outside the piece's paths
// (`outside`: registering a page of the website, a docstring
// in another module, ...), which the session makes itself. The
// session judges which criticism is valid, runs the workflow again with
// `criticisms` for those, and commits.

const ROOT = '/home/tux/Projects/own/reverse-math'

let input = args
if (typeof input === 'string') {
  try {
    input = JSON.parse(input)
  } catch {
    throw new Error('panel: args is a string that is not JSON')
  }
}
const PIECES = (Array.isArray(input) ? input : [input]).filter(Boolean)
if (!PIECES.length) throw new Error('panel: give a piece { task, paths } or an array of them')

function normalise(path) {
  let p = String(path).trim()
  if (p.startsWith(ROOT + '/')) p = p.slice(ROOT.length + 1)
  else if (p.startsWith('/')) throw new Error(`panel: ${path} is outside the repository`)
  p = p.replace(/^(\.\/)+/, '').replace(/\/+$/, '')
  if (!p || p.split('/').includes('..')) throw new Error(`panel: ${path} is not a path in the repository`)
  return p
}

const overlaps = (a, b) => a === b || a.startsWith(b + '/') || b.startsWith(a + '/')

PIECES.forEach((p, i) => {
  if (!p.task || !Array.isArray(p.paths) || !p.paths.length)
    throw new Error(`panel: piece ${i} needs a task and a non-empty paths list`)
  p.paths = p.paths.map(normalise)
})
PIECES.forEach((p, i) =>
  PIECES.slice(i + 1).forEach((q, d) => {
    for (const a of p.paths)
      for (const b of q.paths)
        if (overlaps(a, b)) throw new Error(`panel: pieces ${i} and ${i + 1 + d} overlap at ${a} and ${b}`)
  }),
)

const RESEARCHER =
  'You are a critical, diligent and inventive researcher in mathematical logic, reverse mathematics and interactive theorem proving: the researcher of the panel described in CLAUDE.md ("The panel").'
const COMMUNICATOR =
  'You are a great educator in mathematics and theoretical computer science: the communicator of the panel described in CLAUDE.md ("The panel").'

const rules = p =>
  [
    `Work in ${ROOT}.`,
    `Touch only these paths (relative to the repository root): ${p.paths.join(', ')}.`,
    'An edit the piece needs elsewhere (registering a page or a figure of the website, a docstring in another module, ...) is not made: list it in `outside`, precisely enough for the session to make it.',
    'Commit nothing and run no jj or git command that writes: the session that started this workflow commits.',
  ].join(' ')

const label = (p, i) => `${i}: ${p.paths[0]}${p.paths.length > 1 ? ` +${p.paths.length - 1}` : ''}`

const OUTSIDE = {
  type: 'array',
  description: 'edits needed outside the piece’s paths, for the session to make',
  items: { type: 'string' },
}

const RESEARCH_SCHEMA = {
  type: 'object',
  properties: {
    summary: { type: 'string', description: 'what was changed and why, for the session' },
    explanatory_text_changed: {
      type: 'boolean',
      description: 'true if the change touches module docs, explanatory docstrings, README, DESIGN, the tutorial or the website',
    },
    open_questions: { type: 'array', items: { type: 'string' } },
    outside: OUTSIDE,
  },
  required: ['summary', 'explanatory_text_changed', 'open_questions', 'outside'],
}

const COMMUNICATE_SCHEMA = {
  type: 'object',
  properties: {
    base_op: {
      type: 'string',
      description: 'the jj operation id recorded before any edit of yours',
    },
    summary: { type: 'string', description: 'what was revised, for the researcher and the session' },
    rejected: {
      type: 'array',
      description: 'criticisms not applied, each with the reason (on a Fix run only)',
      items: { type: 'string' },
    },
    outside: OUTSIDE,
  },
  required: ['base_op', 'summary', 'rejected', 'outside'],
}

const COMMENT_SCHEMA = {
  type: 'object',
  properties: {
    looks_good: { type: 'boolean' },
    criticisms: {
      type: 'array',
      items: {
        type: 'object',
        properties: {
          where: { type: 'string', description: 'file and the sentence or passage concerned' },
          issue: { type: 'string' },
          fix: { type: 'string' },
        },
        required: ['where', 'issue', 'fix'],
      },
    },
  },
  required: ['looks_good', 'criticisms'],
}

const ELIAH =
  'Before you write or revise any text that explains something, invoke the `eliah` skill and follow it; where it and the sections "Writing style" and "Docstrings" of CLAUDE.md differ, CLAUDE.md wins. Text that explains nothing (a typesetting fix, a reference table) does not need it.'

const BASE_OP =
  "Before you edit anything, run `jj op log -n1 --no-graph -T 'id.short(16)'` (it snapshots the working copy first) and return that id as `base_op`: the researcher compares against it."

function research(p, i) {
  const hard = p.hard
    ? ' This piece needs the hardest kind of reasoning (a design decision about the definitions, a delicate proof idea): give that argument itself to a Fable 5.2 agent at `high` effort (the Agent tool, model "fable", effort "high") with the researcher brief above, and check what it returns.'
    : ''
  return agent(
    `${RESEARCHER}\n\nMake this change:\n${p.task}${hard}\n\n${rules(p)} Report what you changed, whether it touches explanatory text, and any question only the author can settle.`,
    {
      label: `research ${label(p, i)}`,
      phase: 'Research',
      model: 'opus',
      effort: 'high',
      schema: RESEARCH_SCHEMA,
    },
  )
}

function communicate(p, i, researched) {
  const what = researched
    ? `The researcher has made this change:\n${p.task}\n\nThe researcher's account:\n${researched.summary}\n\nRevise the explanatory text it touches so that a reader understands it easily. Do not change what it claims; where you think a claim is wrong or unclear in substance, say so in your summary instead.`
    : `Make this change to presentation:\n${p.task}`
  return agent(`${COMMUNICATOR}\n\n${BASE_OP}\n\n${what}\n\n${ELIAH}\n\n${rules(p)}`, {
    label: `communicate ${label(p, i)}`,
    phase: 'Communicate',
    model: 'opus',
    effort: 'high',
    schema: COMMUNICATE_SCHEMA,
  })
}

function comment(p, i, communicated) {
  return agent(
    `${RESEARCHER}\n\nThe communicator has revised ${p.paths.join(', ')}. The task was:\n${p.task}\n\nThe communicator's account:\n${communicated.summary}\n\nSee exactly the communicator's changes by comparing each file's current content with its content before they began: \`jj --at-op=${communicated.base_op} --ignore-working-copy file show -r @ PATH\` gives the latter. Comment on those changes only: is everything still correct, claiming neither more nor less than is shown, and consistent with the rest of the repository? A short "looks good" is enough. Give only criticism you would defend, each with the passage it concerns and a fix. Read only: change no file and run no command that writes.`,
    {
      label: `comment ${label(p, i)}`,
      phase: 'Comment',
      model: 'opus',
      effort: 'high',
      schema: COMMENT_SCHEMA,
    },
  )
}

function fix(p, i) {
  const list = p.criticisms
    .map((c, k) => `${k + 1}. ${typeof c === 'string' ? c : JSON.stringify(c)}`)
    .join('\n')
  return agent(
    `${COMMUNICATOR}\n\n${BASE_OP}\n\nThe researcher commented on your revision of ${p.paths.join(', ')} (task: ${p.task}). The session running the panel judged these criticisms valid; apply each:\n${list}\n\n${ELIAH}\n\n${rules(p)} If one cannot be applied as stated, apply its intent and say how; list in \`rejected\` only one you could not apply at all, with the reason.`,
    {
      label: `fix ${label(p, i)}`,
      phase: 'Fix',
      model: 'opus',
      effort: 'high',
      schema: COMMUNICATE_SCHEMA,
    },
  )
}

async function run(p, i) {
  const kind = p.kind === 'presentation' ? 'presentation' : 'content'
  const out = { piece: i, task: p.task, paths: p.paths, kind }

  if (p.criticisms && p.criticisms.length) {
    out.fixed = await fix(p, i)
    return out.fixed ? out : { ...out, failed: 'fix' }
  }

  if (kind === 'content') {
    out.researcher = await research(p, i)
    if (!out.researcher) return { ...out, failed: 'research' }
    if (!out.researcher.explanatory_text_changed) {
      log(`piece ${i}: no explanatory text changed, done after research`)
      return out
    }
  }

  out.communicator = await communicate(p, i, out.researcher)
  if (!out.communicator) return { ...out, failed: 'communicate' }

  out.comment = await comment(p, i, out.communicator)
  if (!out.comment) return { ...out, failed: 'comment' }
  log(
    `piece ${i}: ${out.comment.looks_good ? 'looks good' : `${out.comment.criticisms.length} criticism(s) for the session to judge`}`,
  )
  return out
}

return await parallel(PIECES.map((p, i) => () => run(p, i)))
