/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

/-!
# Clemens

Library root. `lake build` checks every module under `Clemens/` on its own (see `globs` in
`lakefile.toml`): `Clemens.Basic`, `Clemens.Conjecture`, `Clemens.NormalBundle`, `Clemens.ObstructionArithmetic`,
`Clemens.IncidenceRigidityEquivalence` and `Clemens.IncidenceRigidityTheorem`. Several of these are
alternative versions that declare the same names, so they are not imported together.
The separate `OpenFrontiers` library holds the open-frontier hypothesis interfaces.
-/
