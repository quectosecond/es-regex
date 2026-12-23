// V8's verdicts on ECMA-262 patterns, for es-regex's differential tests
// (src/node_differential.rs, through tests/common/node.rs).
//
// Reads JSON lines from stdin, each {"pattern": P, "flags": F, "subject": S},
// with F any of "m" and "s" (the "u" flag is always added) and S a string or
// null, and prints one JSON line for each, in order:
//   {"error": "<name>: <message>"}  if new RegExp(P, "u" + F) threw;
//   {"valid": true}                 if it did not and S is null;
//   {"match": true | false}         otherwise: whether the pattern matches
//                                   somewhere in S (RegExp.prototype.test on
//                                   a fresh object, lastIndex 0, no g or y).
// Runs under Node.js 22.22.2, with no network, and reads nothing but
// stdin.

import { createInterface } from "node:readline";

const compiled = new Map();

function compile(pattern, flags) {
  const key = flags + "\u0000" + pattern;
  if (!compiled.has(key)) {
    try {
      compiled.set(key, { re: new RegExp(pattern, "u" + flags) });
    } catch (e) {
      compiled.set(key, { error: `${e.name}: ${e.message}` });
    }
  }
  return compiled.get(key);
}

const out = [];
const lines = createInterface({ input: process.stdin, crlfDelay: Infinity });
for await (const line of lines) {
  if (line === "") continue;
  const { pattern, flags, subject } = JSON.parse(line);
  const c = compile(pattern, flags);
  if (c.error !== undefined) {
    out.push(JSON.stringify({ error: c.error }));
  } else if (subject === null) {
    out.push(JSON.stringify({ valid: true }));
  } else {
    c.re.lastIndex = 0;
    out.push(JSON.stringify({ match: c.re.test(subject) }));
  }
}
process.stdout.write(out.length === 0 ? "" : out.join("\n") + "\n");
