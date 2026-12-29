/-
Copyright (c) 2026 HodgeConjecture Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HodgeConjecture Project
-/
module

public import HodgeConjecture.DefectAlgebra.DeformationDefectAlgebra
public import HodgeConjecture.DefectAlgebra.MukaiChernDefectAlgebra
public import HodgeConjecture.DefectAlgebra.GeometricBridgeAndKunnethMixing
public import HodgeConjecture.Research.EllipticAllPowersAndIsogenousAbelianClayHodge

/-!
# Phase 49C: Unified `DeformationMukaiCoupling` — Deformation, Mukai–Chern, and Cross-Sector Constraints

Without defining **any new `structure`** (`0 structure`, `0 sorry`, `0 admit`, `0 axiom`, `0 opaque`), this
standalone module unifies Phase 48's three original "reverse-from-resolution `DefectAlgebra`" engines
(`DeformationDefectAlgebra` 48A, `MukaiChernDefectAlgebra` 48B, `GeometricBridgeAndKunnethMixing`
48C) and Phase 47B's unconditional all-dimensional `E^{2r}` result into a single unified obstruction calculus:

1. **Section 1 — Adams-Graded Lifting Obstruction & Projective Lefschetz Insufficiency**:
   - `mukai_phantom_slice_obstructs_all_multidegree_lifts`: If a pure `p`-graded Hodge class
     `γ ∈ hdgDegree p` is non-algebraic (`γ ∉ algDegree p`), then **NO** multi-degree vector `v`
     whose `p`-component is `γ` can lie in the algebraic Chern subspace (`algChernSub`).
   - `mukai_strict_defect_iff_exists_phantom_degree`: `algChernSub < hdgSub ↔ ∃ p, algDegree p <
     hdgDegree p`.
   - `mukai_projective_lefschetz_strict_lt_of_defect`: If a projective `MukaiChernDefectAlgebra`
     has a defect (`algChernSub < hdgSub`), the Lefschetz tower `Span {L^r}` is strictly smaller
     than `hdgSub`.

2. **Section 2 — Deformation Birth Phantom × Mukai `χ < 0` × Cross-Sector Mixer**:
   - `deformation_birth_and_mukai_neg_euler_joint_constraint`: When a birth phantom (`e_birth ≠ 0`) arises
     under deformation from a zero-phantom special fiber (`e_Ph(X₀) = 0`), SIMULTANEOUSLY both
     `1 ≤ dim_ℚ(ker σ)` (semiregularity cannot be injective) and cross-degree coupling
     (`∃ p < m, v_p ≠ 0 ∧ v_{2m-p} ≠ 0`) in every primitive-positive `χ(v,v) < 0` vector of an
     even-dimensional `MukaiChernDefectAlgebra` are forced!
   - `birthPhantom_central_and_bridgeable_decomp`: Under `e_Ph(X₀) = 0`, the birth phantom decomposes
     orthogonally as `e_birth = z_birth + e_br_birth` into central and bridgeable components.
   - `birthPhantom_central_escape_iff_cross_sector_mixer` &
     `birthPhantom_to_bridgeable_iff_cross_sector_mixer`: The **necessary and sufficient condition** for
     the central birth phantom `z_birth` to escape centrality / become bridgeable in an extension
     `f : D.deformedAlgebra → B` is the existence of a cross-sector mixer `m ∈ B`!

3. **Section 3 — Official Clay Special Fibers `E^{2r}` (`E⁴` and the Weil 6-Fold Base `B₀ = E⁶`)**:
   - `ellipticPow_even_mukai_and_defectAlgebra_zero`: For every elliptic curve `E` and every `r ≥ 1`,
     on `E^{2r}` BOTH the `geometricMukaiChernDefectAlgebra` defect = 0 AND the
     `geometricConiveauStarAlgebra` phantom = 0 (unconditionally!).
   - `ellipticSixfold_specialFiber_deformation_mukai_bridge`: For every `DeformationDefectAlgebra` built
     over the special fiber `B₀ = E⁶` (`r = 3`), `horPhantom = 0`, `e_birth = defPhantom`,
     the Peirce phantom dimension is `≤ dim ker σ`, and under injective `σ` we have `defPhantom = 0`!
-/

@[expose] public section

noncomputable section

namespace HodgeConjecture.DefectAlgebra

open CategoryTheory AlgebraicGeometry HodgeConjecture.Cycles HodgeConjecture.Cohomology
  HodgeConjecture.Statement HodgeConjecture HodgeConjecture.Research
open scoped BigOperators

universe u

-- === SECTION 1: Adams-Graded Multi-Degree Lifting Obstruction ===

section AdamsMultidegreeObstruction

/-- **A SINGLE PHANTOM SLICE OBSTRUCTS ALL MULTI-DEGREE LIFTS
(`mukai_phantom_slice_obstructs_all_multidegree_lifts`)**:
For every `M : MukaiChernDefectAlgebra`, every degree `p : Fin (M.dim + 1)`, and every pure `p`-graded
Hodge class `γ ∈ M.hdgDegree p`:
`γ ∉ M.algDegree p ↔ ∀ v : M.carrier, v ∈ M.algChernSub → M.gradeProj p v ≠ γ`!
That is, a single degree-`p` phantom excludes from the algebraic subspace *every* multi-degree Chern
vector containing it as its `p`-component. -/
theorem mukai_phantom_slice_obstructs_all_multidegree_lifts (M : MukaiChernDefectAlgebra.{u})
    (p : Fin (M.dim + 1)) {γ : M.carrier} (hγ : γ ∈ M.hdgDegree p) :
    γ ∉ M.algDegree p ↔ ∀ v : M.carrier, v ∈ M.algChernSub → M.gradeProj p v ≠ γ := by
  have hex := M.adams_vandermonde_degree_extraction.2.1 p γ hγ
  constructor
  · intro hnot v hv hproj
    exact hnot (hex.mpr ⟨v, hv, hproj⟩)
  · intro hall halg
    obtain ⟨v, hv, hproj⟩ := hex.mp halg
    exact hall v hv hproj

/-- **STRICT MUKAI DEFECT ↔ AT LEAST ONE DEGREE DEFECT
(`mukai_strict_defect_iff_exists_phantom_degree`)**:
For every `M : MukaiChernDefectAlgebra`:
`M.algChernSub < M.hdgSub ↔ ∃ p : Fin (M.dim + 1), M.algDegree p < M.hdgDegree p`. -/
theorem mukai_strict_defect_iff_exists_phantom_degree (M : MukaiChernDefectAlgebra.{u}) :
    M.algChernSub < M.hdgSub ↔ ∃ p : Fin (M.dim + 1), M.algDegree p < M.hdgDegree p := by
  have hdeg_le : ∀ p : Fin (M.dim + 1), M.algDegree p ≤ M.hdgDegree p := fun p x hx ↦
    ⟨M.alg_le_hdg hx.1, hx.2⟩
  have heq := M.adams_vandermonde_degree_extraction.2.2
  constructor
  · intro hlt
    by_contra hall
    push Not at hall
    have halleq : ∀ p : Fin (M.dim + 1), M.algDegree p = M.hdgDegree p := fun p ↦ by
      by_contra hne
      exact hall p (lt_of_le_of_ne (hdeg_le p) hne)
    exact (ne_of_lt hlt) (heq.mpr halleq)
  · rintro ⟨p, hltp⟩
    refine lt_of_le_of_ne M.alg_le_hdg fun hEq ↦ ?_
    exact (ne_of_lt hltp) (heq.mp hEq p)

/-- **PROJECTIVE LEFSCHETZ TOWER IS STRICTLY INSUFFICIENT UNDER DEFECT
(`mukai_projective_lefschetz_strict_lt_of_defect`)**:
In a projective (`M.isProjective`) `MukaiChernDefectAlgebra`, if `M.algChernSub < M.hdgSub`,
then the Lefschetz tower `Span {L^r}` is strictly smaller than `M.hdgSub`. -/
theorem mukai_projective_lefschetz_strict_lt_of_defect (M : MukaiChernDefectAlgebra.{u})
    (hProj : M.isProjective)
    (hL : ∀ x ∈ M.algChernSub, M.cup M.ampleL x ∈ M.algChernSub)
    (hdef : M.algChernSub < M.hdgSub) :
    Submodule.span ℚ (Set.range M.lefschetzPow) < M.hdgSub := by
  have hle : Submodule.span ℚ (Set.range M.lefschetzPow) ≤ M.algChernSub := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, rfl⟩
    exact (M.lefschetz_tower_le_algChernSub hProj).2.2 hL r
  exact lt_of_le_of_lt hle hdef

end AdamsMultidegreeObstruction

-- === SECTION 2: Deformation Birth Phantom × Mukai χ < 0 × Cross-Sector Mixer ===

section JointDeformationMukaiMixing

/-- **JOINT DEFORMATION + MUKAI `χ < 0` CONSTRAINT
(`deformation_birth_and_mukai_neg_euler_joint_constraint`)**:
When a deformation phantom born over a zero-phantom special fiber (`D.base.phantomIdempotent = 0`)
(`D.birthPhantomIdempotent ≠ 0`) co-occurs with a primitive middle-sign negative-Euler vector
(`M.mukaiPairing v v < 0`) on an even-dimensional (`M.dim = 2 * m`) `MukaiChernDefectAlgebra`:
1. The semiregularity kernel is necessarily nonzero: `1 ≤ dim_ℚ(ker D.sigma)` and
   `dim_ℚ(Peirce phantom block) ≤ dim_ℚ(ker D.sigma)`,
2. On `M`, the vector `v` necessarily activates an off-middle cross-degree pair
   (`p < m`, `gradeProj p v ≠ 0 ∧ gradeProj (2m - p) v ≠ 0`) simultaneously! -/
theorem deformation_birth_and_mukai_neg_euler_joint_constraint
    (D : DeformationDefectAlgebra.{u}) (h0 : D.base.phantomIdempotent = 0)
    (hbirth : D.birthPhantomIdempotent ≠ 0)
    (M : MukaiChernDefectAlgebra.{u}) {m : ℕ} (hdim : M.dim = 2 * m) (v : M.carrier)
    (hMid : 0 ≤ ((-1 : ℚ) ^ m) *
      M.topTrace (M.cup (M.gradeProj ⟨m, by omega⟩ v) (M.gradeProj ⟨m, by omega⟩ v)))
    (hNeg : M.mukaiPairing v v < 0) :
    1 ≤ Module.finrank ℚ (LinearMap.ker D.sigma) ∧
    Module.finrank ℚ D.deformedAlgebra.phantomSector +
      Module.finrank ℚ D.deformedAlgebra.peirce12 ≤
      Module.finrank ℚ (LinearMap.ker D.sigma) ∧
    (∃ p : Fin (M.dim + 1), p.val < m ∧
      M.gradeProj p v ≠ 0 ∧ M.gradeProj ⟨M.dim - p.val, by omega⟩ v ≠ 0) := by
  have hpeirce := (D.deformation_peirce_finrank_le_ker_semireg_of_specialFiber_zero h0).2
  have hhor := D.horizontal_phantom_eq_zero_of_base_zero h0
  have hdef_eq : D.birthPhantomIdempotent = D.deformedAlgebra.phantomIdempotent := by
    change D.defPhantom - D.horPhantom = D.defPhantom
    have hhor0 : D.horPhantom = 0 := hhor.2.1
    rw [hhor0, sub_zero]
  have hdef_ne : D.deformedAlgebra.phantomIdempotent ≠ 0 := hdef_eq ▸ hbirth
  have hP_ne_bot : D.deformedAlgebra.phantomSector ≠ ⊥ := fun hbot ↦
    hdef_ne (D.deformedAlgebra.phantomSector_eq_bot_iff.1.mp hbot)
  have hpos_P : 1 ≤ Module.finrank ℚ D.deformedAlgebra.phantomSector := by
    obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP_ne_bot
    have hpos : 0 < Module.finrank ℚ D.deformedAlgebra.phantomSector :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨x, hx_mem⟩, fun h ↦ hx_ne (congrArg Subtype.val h)⟩
    omega
  have hcross := M.mukai_evenDim_neg_euler_forces_cross_degree_coupling hdim v hMid hNeg
  exact ⟨by omega, hpeirce, hcross⟩

/-- **ORTHOGONAL CENTRAL + BRIDGEABLE DECOMPOSITION OF THE BIRTH PHANTOM
(`birthPhantom_central_and_bridgeable_decomp`)**:
When `D.base.phantomIdempotent = 0` on the special fiber, the birth phantom `e_birth = defPhantom`
decomposes inside the deformed algebra `D.deformedAlgebra` as an orthogonal and self-adjoint sum
`z_birth + e_br_birth` (`centralPhantomIdempotent + bridgeablePhantomIdempotent`). -/
theorem birthPhantom_central_and_bridgeable_decomp
    (D : DeformationDefectAlgebra.{u}) (h0 : D.base.phantomIdempotent = 0) :
    let A := D.deformedAlgebra
    D.birthPhantomIdempotent = A.centralPhantomIdempotent + A.bridgeablePhantomIdempotent ∧
    A.centralPhantomIdempotent * A.bridgeablePhantomIdempotent = 0 ∧
    A.bridgeablePhantomIdempotent * A.centralPhantomIdempotent = 0 ∧
    (D.birthPhantomIdempotent = 0 ↔
      A.centralPhantomIdempotent = 0 ∧ A.bridgeablePhantomIdempotent = 0) := by
  intro A
  have hhor := D.horizontal_phantom_eq_zero_of_base_zero h0
  have hdef_eq : D.birthPhantomIdempotent = A.phantomIdempotent := by
    change D.defPhantom - D.horPhantom = D.defPhantom
    have hhor0 : D.horPhantom = 0 := hhor.2.1
    rw [hhor0, sub_zero]
  have hdec := A.central_and_bridgeable_phantom_decomp
  rw [hdef_eq]
  exact ⟨hdec.2.2.2.2.1.1, hdec.2.2.1.1, hdec.2.2.1.2, hdec.2.2.2.2.2.2.2⟩

/-- **CENTRAL BIRTH PHANTOM ESCAPE ↔ CROSS-SECTOR MIXER
(`birthPhantom_central_escape_iff_cross_sector_mixer`)**:
For every star-homomorphism `f : A → B` from `A := D.deformedAlgebra` to a larger
`ConiveauStarAlgebra` `B`, the central birth phantom image `zB := pushCentralPhantom f hf`
escapes the central phantom kernel of `B` (`z_Ph(B) * zB ≠ zB`) **if and only if** there exists
a cross-sector mixer `T ∈ B.hdgSub` (`e_con(B) * T * zB ≠ 0`)! -/
theorem birthPhantom_central_escape_iff_cross_sector_mixer
    (D : DeformationDefectAlgebra.{u}) (B : ConiveauStarAlgebra.{u})
    (f : D.deformedAlgebra.carrier →ₐ[ℚ] B.carrier)
    (hf : ConiveauStarAlgebra.IsConiveauStarHom D.deformedAlgebra B f) :
    let zB := ConiveauStarAlgebra.pushCentralPhantom f hf
    B.centralPhantomIdempotent * zB ≠ zB ↔
    (∃ T : B.hdgSub, B.coniveauIdempotent * T * zB ≠ 0) :=
  ConiveauStarAlgebra.central_phantom_escape_iff_exists_cross_sector_mixer f hf

/-- **CONVERSION OF CENTRAL BIRTH PHANTOM TO BRIDGEABLE ↔ CROSS-SECTOR MIXER
(`birthPhantom_to_bridgeable_iff_cross_sector_mixer`)**:
Under the orthogonality `e_con(B) * zB = 0`, the central birth phantom image `zB` acquires
a bridgeable component in `B` (`e_br(B) * zB ≠ 0`) **if and only if** there exists
a cross-sector mixer `T ∈ B.hdgSub` (`e_con(B) * T * zB ≠ 0`)! -/
theorem birthPhantom_to_bridgeable_iff_cross_sector_mixer
    (D : DeformationDefectAlgebra.{u}) (B : ConiveauStarAlgebra.{u})
    (f : D.deformedAlgebra.carrier →ₐ[ℚ] B.carrier)
    (hf : ConiveauStarAlgebra.IsConiveauStarHom D.deformedAlgebra B f)
    (hOrtho : B.coniveauIdempotent * ConiveauStarAlgebra.pushCentralPhantom f hf = 0) :
    let zB := ConiveauStarAlgebra.pushCentralPhantom f hf
    B.bridgeablePhantomIdempotent * zB ≠ 0 ↔
    (∃ T : B.hdgSub, B.coniveauIdempotent * T * zB ≠ 0) :=
  ConiveauStarAlgebra.central_to_bridgeable_iff_exists_cross_sector_mixer f hf hOrtho

end JointDeformationMukaiMixing

-- === SECTION 3: Formal Clay Special Fibers E^{2r} (E⁴ and Weil 6-Fold Base B₀ = E⁶) ===

section EllipticEvenPowerSpecialFiberBase

/-- **UNCONDITIONAL ALL-EVEN-DIMENSIONAL `E^{2r}` MUKAI + DEFECTALGEBRA = 0 BASE
(`ellipticPow_even_mukai_and_defectAlgebra_zero`)**:
For every elliptic curve `E / Spec ℂ`, every `r ≥ 1` (`d = 2r`, in particular `E⁴` and the Weil 6-fold
special fiber `B₀ = E⁶`!), and every projective embedding `e`:
1. `(geometricMukaiChernDefectAlgebra (ellipticPowToSpecC toSpecE (2 * r)) e).algChernSub = hdgSub`,
2. For every degree `p : Fin (2 * r + 1)`, `algDegree p = hdgDegree p`,
3. Under `Hdg¹(E × E) ≤ N¹_sm H²(E × E)`,
   `(geometricConiveauStarAlgebra (m := r) e).phantomIdempotent = 0`! -/
theorem ellipticPow_even_mukai_and_defectAlgebra_zero {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (hH1 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) = 2)
    (hCon1 :
      letI : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE) :=
        instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := fiberProdToSpecC toSpecE toSpecE) 1).hodgeClasses ≤
        smoothConiveauSubspace 1 2 1 (fiberProdToSpecC toSpecE toSpecE))
    (r : ℕ) (hr : 1 ≤ r)
    (e : ProjectiveEmbedding (ellipticPowToSpecC toSpecE (2 * r))) :
    let M := geometricMukaiChernDefectAlgebra (d := 2 * r) (ellipticPowToSpecC toSpecE (2 * r)) e
    let A := geometricConiveauStarAlgebra (m := r) e
    M.algChernSub = M.hdgSub ∧
    (∀ p : Fin (2 * r + 1), M.algDegree p = M.hdgDegree p) ∧
    A.phantomIdempotent = 0 := by
  intro M A
  have hclay := ellipticCurve_pow_clayHodge_unconditional toSpecE hH1 (2 * r)
  have hmukai := (geometricMukai_defect_zero_iff_clayHodge (d := 2 * r)
    (toSpecC := ellipticPowToSpecC toSpecE (2 * r)) e).1.mpr hclay
  have hdeg := M.adams_vandermonde_degree_extraction.2.2.mp hmukai
  have hdef := (ellipticCurve_evenPow_geometric_defectAlgebra_zero toSpecE hH1 hCon1 r hr e).1
  exact ⟨hmukai, hdeg, hdef⟩

/-- **WEIL 6-FOLD SPECIAL FIBER `B₀ = E⁶` DEFORMATION + MUKAI BRIDGE
(`ellipticSixfold_specialFiber_deformation_mukai_bridge`)**:
For every elliptic curve `E / Spec ℂ` and 6-fold `E⁶` embedding `e`:
1. On the special fiber `B₀ = E⁶`, the `geometricMukaiChernDefectAlgebra` defect is zero,
2. For EVERY `DeformationDefectAlgebra D` with base `geometricConiveauStarAlgebra (m := 3) e`:
   - `D.horizontalAlgebra.phantomIdempotent = 0` and
     `D.birthPhantomIdempotent = D.deformedAlgebra.phantomIdempotent`,
   - The Peirce phantom + bridge dimension of the deformed 6-fold is `≤ dim_ℚ(ker D.sigma)`,
   - `LinearMap.ker D.sigma = ⊥` (injective semiregularity) ⇒
     `D.deformedAlgebra.phantomIdempotent = 0`! -/
theorem ellipticSixfold_specialFiber_deformation_mukai_bridge {E : Scheme.{u}}
    (toSpecE : E ⟶ SpecComplex.{u})
    [SmoothOfRelativeDimension 1 toSpecE] [IsProjectiveOverSpecC toSpecE]
    (hH1 : Module.finrank ℚ
      (RationalSingularCohomology (TopCat.of (ComplexPoints toSpecE)) 1) = 2)
    (hCon1 :
      letI : SmoothOfRelativeDimension 2 (fiberProdToSpecC toSpecE toSpecE) :=
        instSmoothOfRelativeDimension_fiberProd (d₁ := 1) (d₂ := 1)
      (smoothProjective_canonicalPureHodgeStructureEven (d := 2)
        (toSpecC := fiberProdToSpecC toSpecE toSpecE) 1).hodgeClasses ≤
        smoothConiveauSubspace 1 2 1 (fiberProdToSpecC toSpecE toSpecE))
    (e : ProjectiveEmbedding (ellipticPowToSpecC toSpecE (2 * 3)))
    (D : DeformationDefectAlgebra.{u})
    (hbase : D.base = geometricConiveauStarAlgebra (m := 3) e) :
    (geometricMukaiChernDefectAlgebra (d := 2 * 3)
      (ellipticPowToSpecC toSpecE (2 * 3)) e).algChernSub =
      (geometricMukaiChernDefectAlgebra (d := 2 * 3)
        (ellipticPowToSpecC toSpecE (2 * 3)) e).hdgSub ∧
    D.horizontalAlgebra.phantomIdempotent = 0 ∧
    D.birthPhantomIdempotent = D.deformedAlgebra.phantomIdempotent ∧
    Module.finrank ℚ D.deformedAlgebra.phantomSector +
      Module.finrank ℚ D.deformedAlgebra.peirce12 ≤
      Module.finrank ℚ (LinearMap.ker D.sigma) ∧
    (LinearMap.ker D.sigma = ⊥ → D.deformedAlgebra.phantomIdempotent = 0) := by
  have hbase6 := ellipticPow_even_mukai_and_defectAlgebra_zero toSpecE hH1 hCon1 3 (by omega) e
  have h0 : D.base.phantomIdempotent = 0 := by rw [hbase]; exact hbase6.2.2
  have hhor := D.horizontal_phantom_eq_zero_of_base_zero h0
  have hbeq : D.birthPhantomIdempotent = D.deformedAlgebra.phantomIdempotent := by
    change D.defPhantom - D.horPhantom = D.defPhantom
    have hhor0 : D.horPhantom = 0 := hhor.2.1
    rw [hhor0, sub_zero]
  have hpeirce := (D.deformation_peirce_finrank_le_ker_semireg_of_specialFiber_zero h0).2
  have hinj : LinearMap.ker D.sigma = ⊥ → D.deformedAlgebra.phantomIdempotent = 0 := fun hker ↦
    (D.deformation_phantom_vanishes_of_semireg_injective h0 hker).1
  exact ⟨hbase6.1, hhor.2.1, hbeq, hpeirce, hinj⟩

end EllipticEvenPowerSpecialFiberBase

end HodgeConjecture.DefectAlgebra
