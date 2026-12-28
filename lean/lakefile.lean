import Lake
open Lake DSL

package obstruction where

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "b19a33db3379b26e9dd8e640ee93c4f0548fca0a"

@[default_target]
lean_lib Obstruction where
  roots := #[`Parity, `Obstruction, `Orientations, `Criterion, `Pair943, `Counterexample, `Paper, `Arithmetic, `Published, `Exact, `Lens, `NoteA, `Doree, `Twisted, `Presentation, `Golden, `F3, `Mech]
