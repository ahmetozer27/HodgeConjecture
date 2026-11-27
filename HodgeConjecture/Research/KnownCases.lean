/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.Legacy.LegacyHodgePackage

/-!
# Known Cases and Structural Reductions

This file tracks proved cases and structural reductions toward the Hodge Conjecture:

1. **Zero-cohomology / vanishing criterion**: Whenever `Hdg^p(X) = ⊥` (e.g., `p > dim X` or
   no non-zero `(p, p)`-classes exist), `SatisfiesHodgeConjectureAt X p` holds trivially.
2. **Spanned-by-algebraic-generators criterion**: If a generating set of `Hdg^p(X)` lies in
   the image of the cycle class map, then `SatisfiesHodgeConjectureAt X p` holds.
3. **Future milestones** (see `RESEARCH_PLAN.md`):
   - `p = 0` (fundamental class `[X]`) and `p = n` (point class `[pt]`)
   - `p = 1` (Lefschetz `(1, 1)` theorem via exponential exact sequence + GAGA)
   - `p = n - 1` (Hard Lefschetz reduction from `p = 1`)
   - Complete intersections, projective spaces `ℙ^n`, Grassmannians, uniruled/Fano threefolds
   - Abelian varieties of low dimension & Weil classes (Moonen-Zarhin, Tankeev, Ribet)
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.Research

open HodgeConjecture.Cycles HodgeConjecture.Legacy

universe u

-- === BÖLÜM 1: Kanıtlanmış Yapısal İndirgemeler (Sıfır Uzay ve Üreteç Kümesi) ===

/-- If a smooth projective Hodge package has no non-zero Hodge classes at codimension `p`
(for example when `p > dim X`), then the Hodge conjecture at codimension `p` holds. -/
theorem satisfiesHodgeConjectureAt_of_hodgeClasses_eq_bot
    (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ)
    (hbot : (X.cohomology p).hodgeClasses = ⊥) :
    SatisfiesHodgeConjectureAt X p := by
  intro α hα
  rw [hbot, Submodule.mem_bot] at hα
  subst hα
  exact ⟨0, map_zero _⟩

/-- Generator reduction: to prove `SatisfiesHodgeConjectureAt X p`, it suffices to find a subset
`S ⊆ H^{2p}(X, ℚ)` whose `ℚ`-span contains `Hdg^p(X)` such that every `s ∈ S` is algebraic. -/
theorem satisfiesHodgeConjectureAt_of_span_generators
    (X : SmoothProjectiveHodgePackage.{u}) (p : ℕ)
    (S : Set (X.cohomology p).carrier)
    (hspan : (X.cohomology p).hodgeClasses ≤ Submodule.span ℚ S)
    (halg : ∀ s ∈ S, s ∈ X.algebraicClasses p) :
    SatisfiesHodgeConjectureAt X p := by
  rw [satisfiesHodgeConjectureAt_iff_algebraicClasses_eq]
  refine le_antisymm (X.algebraicClasses_le_hodgeClasses p) ?_
  exact le_trans hspan (Submodule.span_le.mpr halg)

end HodgeConjecture.Research
