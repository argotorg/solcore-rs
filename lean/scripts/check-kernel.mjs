// The proof policy of the protected modules: the roots below and every module of the project
// they import. Two checks:
//   1. the source of each protected file has none of the forbidden words or forms;
//   2. `scripts/kernel-policy.lean` checks the built modules: every constant they declare
//      reaches no assumption beyond Lean's three, and every theorem reaches no project constant
//      whose executed code may differ from the checked one (see
//      `Solcore/Prove/Tactic/Test/Axioms.lean`). Of what Lean generates, it admits the
//      `T.ctorIdx` of an inductive type with its alternative implementation, which reads the
//      constructor's tag, and the `_functional` of a definition by `partial_fixpoint`, which has
//      no executable code. Run it after `lake build`.
// `--source-only` runs the first check alone. A root or an imported project module that is
// missing is an error.
import { readdirSync, readFileSync, statSync, existsSync } from "node:fs";
import { join, relative } from "node:path";
import { fileURLToPath } from "node:url";
import { spawnSync } from "node:child_process";

const root = join(fileURLToPath(new URL("..", import.meta.url)));
const kernelRoots = [
  "Solcore/Abi",
  "Solcore/Abi.lean",
  "Solcore/Core",
  "Solcore/Util",
  "Solcore/ContractRuntime",
  "Solcore/Resolved",
  "Solcore/Resolved.lean",
  "Solcore/SourceSemantics",
  "Solcore/SourceSemantics.lean",
  "Solcore/Synthesis/Source/ScalarMeaning",
  "Solcore/TypeSystem",
  "Solcore/TypeSystem.lean",
  "Solcore/Frontend",
  "Solcore/Frontend.lean",
  "Solcore/Syntax",
  "Solcore/Workspace",
  "Solcore/Workspace.lean",
  "Solcore/Evm",
  "Solcore/Prove",
];
// Library roots of the project; an import of another root is Lean's toolchain.
const projectLibraries = ["Solcore", "Tests", "SolStd", "SolcoreSource", "SolcoreSourceChecked",
  "SolcoreSourcePublished"];
const forbidden =
  /\b(sorry|admit|partial|unsafe|axiom|noncomputable|extern|implemented_by|native_decide|ofReduceBool|trustCompiler|sorryAx|skipKernelTC)\b|\+native\b/;
// Files that name a forbidden form to check it, with the form they may name.
const allowed = new Map([
  // It switches kernel checking back on to check a copy of each declaration.
  ["Solcore/Prove/Tactic/Test/Axioms.lean", /^\s*let options := \(← getOptions\)\.setBool `debug\.skipKernelTC false$/],
]);
const errors = [];

function filesUnder(path, into) {
  for (const name of readdirSync(path)) {
    const child = join(path, name);
    if (statSync(child).isDirectory()) {
      filesUnder(child, into);
    } else if (name.endsWith(".lean")) {
      into.push(relative(root, child));
    }
  }
}

const starts = [];
for (const kernelRoot of kernelRoots) {
  const path = join(root, kernelRoot);
  if (!existsSync(path)) {
    errors.push(`${kernelRoot}: a protected root does not exist`);
  } else if (statSync(path).isDirectory()) {
    filesUnder(path, starts);
  } else {
    starts.push(kernelRoot);
  }
}

const importLine = /^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.']+)/;
const protectedFiles = new Set();
const pending = [...starts];
while (pending.length > 0) {
  const file = pending.pop();
  if (protectedFiles.has(file)) continue;
  protectedFiles.add(file);
  const lines = readFileSync(join(root, file), "utf8").split("\n");
  lines.forEach((line, index) => {
    const imported = importLine.exec(line);
    if (imported) {
      const module = imported[1];
      if (projectLibraries.includes(module.split(".")[0])) {
        const target = `${module.replaceAll(".", "/")}.lean`;
        if (existsSync(join(root, target))) {
          pending.push(target);
        } else {
          errors.push(`${file}:${index + 1}: imports ${module}, which has no source file`);
        }
      }
    }
    const exempt = allowed.get(file);
    if (forbidden.test(line) && !(exempt && exempt.test(line))) {
      errors.push(`${file}:${index + 1}: ${line.trim()}`);
    }
  });
}

if (errors.length > 0) {
  throw new Error(`the protected modules break the proof policy:\n${errors.join("\n")}`);
}

const modules = [...protectedFiles].sort().map((file) => file.slice(0, -5).replaceAll("/", "."));
if (!process.argv.includes("--source-only")) {
  const run = spawnSync("lake", ["env", "lean", "--run", "scripts/kernel-policy.lean", ...modules], {
    cwd: root,
    encoding: "utf8",
    maxBuffer: 64 * 1024 * 1024,
  });
  process.stdout.write(run.stdout ?? "");
  process.stderr.write(run.stderr ?? "");
  if (run.status !== 0) {
    throw new Error(`the built protected modules break the proof policy (exit ${run.status})`);
  }
}

console.log(`semantic kernel policy verified: ${modules.length} protected modules`);
