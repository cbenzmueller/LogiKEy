# Sound and Complete Calculi for Deep and Shallow Embeddings of Modal Logics in HOL

Formal development for the paper of the same title.
Authors: Christoph Benzmüller and Luca Pasetto.

It extends the AFP entry FaithfulPMLinHOL (see also `../2025-CADE-DeepShallow`) with
Hilbert calculi on the deep embedding of propositional modal logic, soundness,
model existence for abstract consistency classes, strong completeness for the
logics of the modal cube and five further logics, cut-free tableau calculi,
and the transfer of derivability to the two shallow embeddings. The results are
formalised twice, in Isabelle/HOL and in Lean 4 without Mathlib.

## Contents

| Path | Content |
|---|---|
| `Isabelle/FaithfulPMLinHOL/` | the AFP entry FaithfulPMLinHOL, unchanged, with the sessions `FaithfulPMLinHOL_Calculi` (in `Calculi/`) and `FaithfulPMLinHOL_Nitpick` (in `Nitpick/`) on top of it |
| `PML/`, `PML.lean` | the Lean 4 development |
| `Check.lean` | the main theorems, with an audit of the axioms they depend on |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | the Lean build files |
| `NAMES.md` | the correspondence of the Isabelle and the Lean declarations |
| `measurements/` | the scripts behind the measurements of Sect. 12 of the paper |

## Checking the Isabelle development

Isabelle2025-2 or Isabelle2026:

```
cd Isabelle/FaithfulPMLinHOL
isabelle build -d . -b FaithfulPMLinHOL
isabelle build -d . FaithfulPMLinHOL_Calculi
isabelle build -d . FaithfulPMLinHOL_Nitpick
```

## Checking the Lean development

Lean 4 release 4.35.0, which `elan` selects from `lean-toolchain`:

```
lake build --wfail
lake env lean Check.lean
```

## Measurements

The scripts in `measurements/` were written for the repository in which this
development was prepared. The paths in `measurements/README.md` are relative to
that repository, where this directory is `paper/measurements/`, and the
revisions named there are revisions of that repository. `codelines_saved.sh`,
`sweep.py` and `classify.py` read its history and do not run on this copy.
