# Reproducing the measurements of the paper

All commands run from the repository root. `codelines_saved.sh`, `sweep.py`
and `classify.py` read the git history and need a clone of the repository; the
ancillary files of the arXiv version have no history.

## Line and symbol counts (Table 4, Sect. 12)

`paper/table3.sh` writes `paper/table3.tex`, `paper/table-layers.tex` and
`paper/figures.tex` from the current sources.

## Build times (`ARTIFACT.md`)

`bash check.sh` for Lean (after `rm -rf .lake/build`), and
`./check-isabelle.sh` or `isabelle build -c -d Isabelle/FaithfulPMLinHOL ...`
for Isabelle. The recorded runs are in `VERIFICATION.md`.

## What the automation saved (Sect. 12, "Proof search in Isabelle/HOL")

The saving is counted in code lines, as in the table of the paper: non-blank
lines outside `text`, `section` and comment blocks, removed from the `.thy`
files by these commits:

| Part | Commits | Code lines |
|---|---|---|
| `auto`, `blast`, `metis`, `meson` | 9f86b65 (1011), c2a40ba (550) | 1561 |
| `sledgehammer`, first run | 6938694 (148), 9576383 (318) | 466 |
| `sledgehammer`, second run | 6c604a2 (480), 2fd1167 (970) | 1450 |
| locale interpretations | a8aa194 | 212 |

```bash
bash paper/measurements/codelines_saved.sh
```

The raw line counts of `git show --numstat` differ by a few lines (1553, 466,
1452, 212).

The numbers of goals visited (2445, all goals of fourteen theories, in the first
run; 454, the structured proof steps of all theories, in the second), of blocks rejected in the first
run (76) and of proofs not adopted in the second (24) are taken from the
messages of 9576383 and 2fd1167; they are not recomputed.

The premises of the 259 proofs found by `sledgehammer`:

```bash
python3 paper/measurements/sweep.py calls.json        # the 259 proofs and their premises
MAIN_FACTS_OUT=$PWD/main_facts.txt \
  isabelle build -d paper/measurements/main_facts Main_Facts   # fact names of Main
python3 paper/measurements/classify.py calls.json main_facts.txt
```

`sweep.py` extracts each added one-line proof from the diffs of the four
`sledgehammer` commits and the premises it cites. `classify.py` prints the
number of proofs and premise occurrences (259 and 1443; a proof is a place in
the diff, and 241 of the 259 remain in the final sources), every premise that is
not a name of the development, and every premise whose name also matches a
fact of `Main`. The classification matches names; the five lemmas of `Main`
named in the paper were identified by inspecting this list.

## Countermodels of T on the frames of KD45 (Sect. 12, "Model finding")

```bash
python3 paper/measurements/nitpick_count.py
```

prints, for two and three worlds, the number of countermodels and of their
isomorphism classes (2 and 1; 27 and 5). The `nitpick` runs themselves are in
the session `FaithfulPMLinHOL_Nitpick`.

## Premise selection in the Lean core (Sect. 12, "Proofs in Lean")

```bash
for f in paper/measurements/grind_suggestions/*.lean; do echo "== $f"; lake env lean "$f"; done
```

Each file states one rule of Lemma `lem:local`(2) (double negation
elimination, contraposition, reductio) and proves it by `grind +suggestions`
with Lean's built-in suggestion engine (Lean 4.35.0). With the whole development
imported (`with_lemmas_*`) the call succeeds, because the engine selects the
development's own lemma for the rule. With only `PML.Calculus` imported
(`without_lemmas_*`) it fails. The files are not part of the Lean build.
