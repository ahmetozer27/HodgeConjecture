# Technical Report 28: CY4 Master Semi-Regularity Exact Equality, Universal `K3 × K3` Rank-2 Mod-4 Law & Repaired RM Windows (`χ = 26` & `SU(4)` `χ = 24`), `X₆` General-Rank `mod 2r` / Rank-4 Steiner, Abelian Serre `μ`-Instability & Verbitsky–Fujiki / `ℝ⁸` Spin(7) Identities (Phase 102)

- **Lean 4 Module:** [`HodgeConjecture/Research/UniversalSemiregularityEqualityRMK3RepairedWindowsAndRank4SteinerClosure.lean`](../HodgeConjecture/Research/UniversalSemiregularityEqualityRMK3RepairedWindowsAndRank4SteinerClosure.lean)
- **Root Import:** [`HodgeConjecture.lean`](../HodgeConjecture.lean) (§48)
- **Test Gate:** [`Tests/SanityTests.lean`](../Tests/SanityTests.lean) (`TEST 62`), [`Tests/AxiomCheck.lean`](../Tests/AxiomCheck.lean) (`+7` public theorems)
- **Protocol Compliance:** **`0` new `structure`**, **`0` `sorry` / `admit` / custom `axiom` / `opaque` / `native_decide`**, **`0` No-Go walls in Lean code** (all Phase 102 obstructions `102B-W1..W4` and `102A-W1..W3` are archived strictly in [`../logs/dead_ends.md`](../logs/dead_ends.md)).

---

## 1. Summary of Kernel-Verified Public Theorems (`7` Theorems)

1. **`cy4_master_semiregularity_exact_equality`** *(Phase 102-A)*:
   Upgrades Report 27 Theorem 4 to an **exact equality** over any field `K`, finite-dimensional `V, W`, nondegenerate symmetric bilinear equivalence `B : V ≃ₗ[K] Dual K V`, and linear map `σ : V →ₗ[K] Dual K W`:
   $$\operatorname{finrank}_K(\operatorname{range}(\sigma \circ B^{-1} \circ \sigma^{\mathrm{flip}})) + \operatorname{finrank}_K(\ker\sigma) + \operatorname{finrank}_K\bigl(\ker\sigma \cap (\ker\sigma)^{\perp_B}\bigr) = \operatorname{finrank}_K(V).$$

2. **`k3xk3_rank2_mod4_and_repaired_rm_windows`** *(Phase 102-A)*:
   - Proves the **Universal `K3 × K3` Rank-2 Mod-4 Law:** for all integral rank-2 locally-free data satisfying `12 ∣ (2 m₁ m₂ + G₂ - 4(a₁ m₂ + a₂ m₁ + g₁₂))`, `4 ∣ χ(E, E) - 2 a₁ a₂`.
   - Proves **Repaired Window #1** (`c₁ = H₁ + H₂`, `χ(E, E) = 26`, `dim Ext²₀ = 22 == c_NL(Δ)`): `(4 p₁ - 7)(4 p₂ - 7) = 49 + 8 k₂² - 40 D` with `2 ∣ p₁ + p₂` (`mᵢ = 2 pᵢ`) implies `12 ∣ num₄` and exact `χ(E, E) = 26`, with certified witnesses for `D ∈ {2, 3, 5, 7, 11}`.
   - Certifies **Repaired Window #2** (`r = 4` locally-free `SU(4)`, free `c₄ > 0`, `χ(E, E) = 24`, `dim Ext²₀ = 20 == c_NL`) for `D ∈ {2, 3, 5}` (`(5, 6, 28)`, `(5, 7, 56)`, `(5, 5, 110)`).

3. **`k3xk3_caseB_odd_parity_and_brauer_twisted_identity`** *(Phase 102-A)*:
   Proves `3 m₂ = 20 D - 15 ⇒ m₂ % 2 = 1` for all `D : ℤ`, and proves that the Brauer-twisted rank-2 equation `(u - 2)(m₂ - 3) = 24 - 22 D` (`D ≥ 2, m₂ ≥ 4`) forces `u ≤ 1` and odd `m₂` for every `u ∈ {-1, 0, 1}` when `2 ∣ D`.

4. **`x6_general_rank_mod2r_and_rank4_steiner`** *(Phase 102-B)*:
   Proves the general-rank `X₆` corrected Schwarzenberger identity (`12 ∣ c₂² - 2 c₄ - 15 d₂ ⇒ χ(E, E) ≡ c₂² (mod 2 r)` for all `r ≥ 1`), together with the rank-4 Steiner slope `c₄ / d₂² = 41 / 120 > 5 / 24` and unbounded `χ(E'_k, E'_k) = 32 - 600 k² - 640 k⁴ ≤ -1208 < 0` (`∀ k ≥ 1`).

5. **`abelian_surface_serre_rank_ge3_mu_instability`** *(Phase 102-B)*:
   Proves for every `r ≥ 3` and `k < b` that `((r - 1) b + k) / r < b` (universal `μ`-instability of rank `r ≥ 3` locally-free Serre extensions of a CY4 abelian surface with `ω_A = O_A`).

6. **`verbitsky_fujiki_double_point_and_r8_kahler_spin7_identities`** *(Phase 102-A & 102-B)*:
   Proves the closed-form pure-scaling Verbitsky–Fujiki double-point polynomial `3(11 D² - 220 D + 200) < 0` for `1 ≤ D ≤ 19` (`D = 1..5 ⇒ -27, -588, -1083, -1512, -1875`) and the exact `ℝ⁸` 4-component Chern–Weil Kähler / `Spin(7)` energy identities (`∫ tr(F²) ∧ Re Ω = 0 ⇒ Spin(7) ⇔ HYM`).

7. **`phase102_semiregularity_rm_k3_repaired_and_x6_rank4_master_synthesis`**:
   Master synthesis combining the principal claims of Phase 102.

---

## 2. Verification Record

- **Status:** **PASSED (`EXIT 0`, `0` warnings across the entire 206-file Lean 4 library & test suite).**
- **Module Compile Time:** `4.5s` (`UniversalSemiregularityEqualityRMK3RepairedWindowsAndRank4SteinerClosure.lean`, `306` LOC, `7` public theorems, `0` new `structure`, `0` `sorry`, `0` `native_decide`).
- **Full Suite:** `TEST 62 / 62` (`Tests/SanityTests.lean`), `2,241 / 2,241` kernel `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`.
- **Verification Log:** [`logs/runs/test_20261216_214156.log`](../logs/runs/test_20261216_214156.log).
