"""Fresh build, transitive axiom check and kernel replay for balanced chains."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AUDIT = """run_cmd do
  let env ← getEnv
  let mut closure : CollectAxioms.State := {}
  let mut total := 0
  let mut compiled := 0
  let mods : Array String := @MODULES@
  for md in mods do
    let some idx := env.getModuleIdx? md.toName | throwError "missing {md}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "missing {md}"
    for n in data.constNames do
      let some ci := env.find? n | throwError "missing {n}"
      match ci with
      | .axiomInfo _ =>
        if !ci.isUnsafe then throwError "local assumption {n}"
        compiled := compiled + 1
      | .thmInfo _ =>
        let (_, next) := ((CollectAxioms.collect n).run env).run closure
        closure := next
        total := total + 1
      | _ => pure ()
  IO.println ("Compiler-only unsafe placeholders outside proofs " ++ toString compiled)
  IO.println ("Theorem declarations including generated ones " ++ toString total)
  IO.println ("Transitive axioms " ++ (toJson (closure.axioms.toList.map Name.toString)).compress)
"""


def require(p, why):
    if not p:
        raise RuntimeError(why)

DEFS = ["word", "paint", "hist", "marked", "ways", "mass", "good", "tapes"]
THEOREMS = ["ordered", "recover", "marks", "strict", "hist_injective", "single", "weighted",
            "ways_count", "mass_cons", "continuations", "from_empty", "normalization"]


MODULES = {
    "ChainHistogram": (DEFS, THEOREMS),
    "ChainSchedules": (
        ["Law", "terminal", "join", "independent", "Store", "read", "different", "common",
         "Slot", "Tape", "Plan", "order", "schedule", "volume", "Within", "cuts"],
        ["finiteTape", "tape_inhabited", "count_perm", "count_blocks", "Law.uniform",
         "Law.support", "two_grids", "within_iff", "stays", "positive_volume",
         "exact_count", "same_cuts", "conditional"]),
    "ChainWords": (
        ["Match", "byColor", "size", "hist", "waysToMatch", "kids", "equalCounts", "exchange",
         "perms", "choices", "assemble", "Draws", "segments", "BlockBijections", "UrnChoices"],
        ["no_match", "count_match", "get_size", "matches_of_eq", "matches_of_ne", "child",
         "no_transfer", "per_word", "draws_card", "segment_hist", "exchange_slots",
         "slot_counts", "division", "witness_iff"]),
    "ChainCopies": (
        ["Place", "Tape", "Layout", "Output", "origin", "value", "Valid", "Start", "Certificates",
         "weight", "total"],
        ["retained", "generated", "compatible", "sorted_packet", "packet_size", "forced",
         "start_count", "multiplicity", "regroup", "concentration", "normalization", "atom"]),
    "ChainSwaps": (
        ["Slot", "owner", "initial", "Tree", "Earlier", "previous", "layout", "Shuffles",
         "moves", "Fixed", "Orbit", "cycles", "fixedWith", "types"],
        ["continuation", "root_size", "branch_size", "paired", "balance", "conservation",
         "group_mass", "per_text", "fixing", "double_count", "fixed_total", "by_histogram",
         "shuffles_card", "counted", "growing", "product_identity"]),
    "ChainCut": (
        ["Point", "Hits", "link", "Pieces", "port", "endsAt", "Away", "parts", "index",
         "Stable", "unpack", "Draw", "origin", "shifted", "Fixes", "Invariant", "fixed",
         "prescribed"],
        ["joined", "separate", "at_port", "at_step", "onto", "recover", "kept", "static",
         "count_in", "multiplicity", "regroup", "single_block", "volume", "average",
         "invariant_bound"]),
    "ChainTransfer": (
        ["inside", "view", "Closed", "sample", "parallel", "Room", "largest", "both",
         "biggest", "rounds", "allWords", "oneType", "stops"],
        ["view_shift", "reindex", "average", "from_law", "within_mul", "unit_within",
         "available", "schedules", "unweighted", "cap", "total_slots", "flip_all", "flip_one"]),
    "ChainCover": (
        ["hist", "mass", "hit", "fixed", "Trial", "score", "moment", "successes", "remains",
         "initial", "cut", "panel"],
        ["perm_hist", "sizes", "mass_pos", "count", "single", "joint", "lifted", "double", "first",
         "second", "cs", "fraction", "subset", "merge", "choose", "block", "amplify",
         "cover", "simultaneous", "length", "prefix_size", "prefix_mono", "assemble",
         "binary"]),
    "ChainSides": (
        ["width", "index", "Book", "Route", "play", "small", "front", "axis", "lay", "paired",
         "exchange", "doubled"],
        ["early", "late", "budget", "front_axis", "presentations", "simultaneous_orders",
         "family", "rotate", "exchange_fixed", "exchange_hist", "doubled_inj", "lift_type",
         "total", "binary_family"]),
    "ChainMean": (
        ["plans", "Pair", "split", "total", "N", "price", "fee", "byType", "unrestricted"],
        ["npos", "fork_size", "diag", "step", "price_pos", "cost", "charged", "terminal",
         "estimate", "average", "local_bound", "bound", "crop_first", "crop_second",
         "crop_joint"]),
    "ChainDraw": (
        ["Deck", "route", "merge", "D", "P", "Run", "put", "cross", "matchPerm", "measured",
         "GridEstimate", "Promise"],
        ["read_deck", "transport", "compare", "moment_bound", "plans_pos", "build"]),
    "ChainGaps": (
        ["Marks", "valid", "lo", "hi", "length", "factor", "mass", "gain"],
        ["left", "right", "lower", "upper", "lt_next", "fiber", "same", "lo_union", "hi_union",
         "mass_pos", "gain_pos", "split", "shift", "first_cost", "joint_cost", "gain_swap"]),
    "ChainScale": (
        ["H", "point", "grid", "coarse"],
        ["pos", "succ", "divides", "multiple", "odd", "coarse_dvd", "erase", "available",
         "separate", "distance", "cost", "charge", "empty", "product"]),
    "ChainGrid": (
        ["keep", "Fits"],
        ["decompose", "keep_fork", "spacing", "combine", "fork_ok", "small_more", "clipped",
         "grids"]),
    "ChainLayout": (
        ["tag", "K", "R", "color", "Space", "encode", "E", "Shape", "tree", "blocks", "A",
         "rename", "productMap", "Shape.prior"],
        ["color_size", "root_tag", "color_root", "label", "marked", "full", "counted", "value"]),
    "ChainScan": (
        ["start", "L", "R", "apart", "la", "ra", "label", "pop"],
        ["agreeL", "agreeR", "zeroL", "someL", "someR", "unequal", "earlyR", "earlyL",
         "earlier", "right_flip", "left_flip", "parent", "shape", "missing", "population",
         "weights", "tally2", "root_count", "count_sides", "count_overlap", "vertices", "edges"]),
    "ChainAssembly": (
        [],
        ["preserving", "block_law", "expectation", "estimate", "finite_family"]),
    "ChainFinal": (
        ["bit", "seq", "Balanced"],
        ["bit_eq", "measure", "translates", "arrange", "seq_size", "grows", "occurs", "advance",
         "steps", "prefixes", "signed", "scale", "growth", "exponent", "balanced_chains"]),
}


def verify(lean, mathlib, replay, build):
    files = [HERE / (n + ".lean") for n in MODULES]
    sources = {p: p.read_bytes() for p in (*files, Path(__file__), replay)}
    require(not any(build.iterdir()), "Use an empty build directory")
    lake = mathlib.resolve() / ".lake"
    require((lake / "build/lib/Mathlib/Data/Sym/Card.olean").is_file(),
                  "Build Mathlib.Data.Sym.Card in the Lean 4.12.0 Mathlib checkout first")
    libs = [build, lake / "build/lib"] + [p / ".lake/build/lib" for p in
        sorted((lake / "packages").iterdir()) if p.is_dir()]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)), LEAN_NUM_THREADS="4")

    def run(*args):
        proc = subprocess.run([str(lean.resolve()), *map(str, args)], cwd=build, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        out = proc.stdout.decode("utf8", "replace").strip()
        require(not proc.returncode and "sorryAx" not in out and "warning:" not in out,
                      out or args)
        return out

    version = run("--version")
    require("version 4.12.0," in version, version)
    print(version, flush=True)
    built = []
    keys = []
    prints = []
    for source in files:
        raw = sources[source].decode("utf8")
        require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b",
                                    raw), source)
        require(all(m.startswith("Mathlib.") or m in built
                          for m in re.findall(r"^import\s+([\w.]+)", raw, re.M)), source)
        mod = source.stem
        output = run("--root=" + str(HERE), "-o", build / (mod + ".olean"), source)
        require(not output, output)
        built.append(mod)
        print("Compiled " + mod, flush=True)
        defs, thms = MODULES[mod]
        prints.extend(f"#print {mod}.{k}\n" for k in defs)
        keys.extend(mod + "." + k for k in thms)
    check = build / "Check.lean"
    command = AUDIT
    check.write_text("".join(f"import {mod}\n" for mod in built)
                     + "import Lean\nopen Lean Elab Command\n"
                     + "set_option maxHeartbeats 0\nset_option pp.proofs false\n"
                     + "".join(prints)
                     + command.replace("@MODULES@", "#" + json.dumps(built))
                     + "".join(f"#check {k}\n#print axioms {k}\n" for k in keys), encoding="utf8")
    report = run(check)
    names = re.findall(r"^'([^']+)' (?:depends on axioms|does not depend on any axioms)", report, re.M)
    require(names == keys, names)
    axioms = json.loads(re.search(r"^Transitive axioms (.+)$", report, re.M)[1])
    require(set(axioms) <= ALLOWED, axioms)
    total = int(re.search(r"^Theorem declarations including generated ones (\d+)", report, re.M)[1])
    print(report, flush=True)
    result = run("--run", replay.resolve(), *built)
    require(result == f"Kernel replay passed for {total} theorems from {len(built)} local modules.", result)
    require(all(p.read_bytes() == b for p, b in sources.items()), "Source changed during run")
    print(result)
    print("ChainFinal.balanced_chains proves the existence, alternating chains and size "
          "assertions of Theorem 1 for every prescribed equal split of a finite set. "
          "Randomized construction costs and success probability, and the rank application, "
          "are written arguments.")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--mathlib", type=Path, default=ROOT / "work/m")
    ap.add_argument("--lean", type=Path, default=ROOT / "work/lean-4.12.0-windows/bin/lean.exe")
    ap.add_argument("--replay", type=Path, default=HERE.parent / "carry-scaling-audit/Replay.lean")
    ap.add_argument("--build", type=Path, help="Retain fresh objects for the research inventory")
    args = ap.parse_args()
    if args.build:
        args.build.mkdir(parents=True, exist_ok=True)
        verify(args.lean, args.mathlib, args.replay.resolve(), args.build.resolve())
    else:
        with TemporaryDirectory(prefix="histogram-") as tmp:
            verify(args.lean, args.mathlib, args.replay.resolve(), Path(tmp).resolve())
