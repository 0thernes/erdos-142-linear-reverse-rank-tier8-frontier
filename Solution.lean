/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Palomar-grade Solutions, Non-Vacuity Witnesses, and Adversarial Falsification Tests
(`Solution.lean`) for `0thernes/erdos-142-linear-reverse-rank-tier8-frontier`.
Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/
import Challenge
import LinearFrontier

namespace Solution

open LinearFrontier
open LinearFrontier.QRat
open LinearFrontier.P1LinearReverseRank
open LinearFrontier.P2NonAbelian
open LinearFrontier.P2bHeisenbergF5
open LinearFrontier.P3Tier8Rankin
open LinearFrontier.P4Paley
open LinearFrontier.P5AllDimShannon
open LinearFrontier.P6SheraliAdamsR3
open LinearFrontier.P7CombinatorialGamesAndCubes

/-! ## Section 1: Exact Solutions to All 7 Challenges (`C1`–`C7`) -/

theorem solve_C1 : Challenge.C1_LinearReverseRank3Tensor :=
  fun hp T => bilateral_analytic_partition_rank_equivalence hp T

theorem solve_C2 : Challenge.C2_HeisenbergF5AndNonAbelianFamilies :=
  ⟨heis_f5_prog3ap_exact_25,
   r3_odd_cyclic_strict_half,
   dihedral_prog3ap_doubling,
   dicyclic_prog3ap_exact_all_m⟩

theorem solve_C3 : Challenge.C3_Tier8Rankin254AndAllTier86x :=
  ⟨all_tier_rankin_baseline_closed_form_all_n,
   tier8_all_128_lengths_beat_rankin_and_obryant,
   all_tier_rankin_beat_86x_all_n_ge_7⟩

theorem solve_C4 : Challenge.C4_PaleySarkozy14Primes557to709 :=
  ⟨exact_sarkozy_557, exact_sarkozy_569, exact_sarkozy_577, exact_sarkozy_593,
   exact_sarkozy_601, exact_sarkozy_613, exact_sarkozy_617, exact_sarkozy_641,
   exact_sarkozy_653, exact_sarkozy_661, exact_sarkozy_673, exact_sarkozy_677,
   exact_sarkozy_701, exact_sarkozy_709⟩

theorem solve_C5 : Challenge.C5_AllDimShannonInfiniteAndC101 :=
  ⟨all_dim_all_scale_shannon_beats_square,
   seven_new_shannon_records_C69_to_C101⟩

theorem solve_C6 : Challenge.C6_SheraliAdamsR3Separation :=
  ⟨indicator_is_SAR3Feasible,
   pure_atom4_barrier_half_all_N,
   pure_atom4_violates_ap2,
   fun hF => sa_r3_N17_strict_beat_sa_r2 hF,
   fun N {_ _} hF => sa_r3_all_N_asymptotic_subadditivity N hF⟩

theorem solve_C7 : Challenge.C7_WaiterClientAllKSatAndHilbertCube :=
  ⟨waiter_client_3ap_discard_odd_all_N,
   waiter_client_3ap_take_odd_all_N,
   all_k_saturation_quadratic_lower,
   exact_sat3_double_jump_16_to_19,
   hilbert_cube_density_all_d⟩

theorem solve_all_linear_frontier :
    Challenge.C1_LinearReverseRank3Tensor ∧
    Challenge.C2_HeisenbergF5AndNonAbelianFamilies ∧
    Challenge.C3_Tier8Rankin254AndAllTier86x ∧
    Challenge.C4_PaleySarkozy14Primes557to709 ∧
    Challenge.C5_AllDimShannonInfiniteAndC101 ∧
    Challenge.C6_SheraliAdamsR3Separation ∧
    Challenge.C7_WaiterClientAllKSatAndHilbertCube :=
  ⟨solve_C1, solve_C2, solve_C3, solve_C4, solve_C5, solve_C6, solve_C7⟩

/-! ## Section 2: Non-Vacuity Witnesses (Every Conditional Hypothesis Bundle Is Satisfiable) -/

namespace NonVacuity

/-- P1 Non-Vacuity: Concrete trilinear form `diagT3_F3` on `𝔽_3^2 × 𝔽_3^2 × 𝔽_3^2` realizes
    `zeroSetCard = 25`, analytic bias `r = 2`, and slice rank `≤ 26`. -/
theorem p1_tensor_nonvacuity :
    zeroSetCard (by decide : 0 < 3) diagT3_F3 = 25 ∧
    3 ^ (2 + 2) ≤ 3 ^ 2 * zeroSetCard (by decide : 0 < 3) diagT3_F3 ∧
    HasSliceRankLe (by decide : 0 < 3) diagT3_F3 26 :=
  nonvacuity_diagT3_F3

/-- P2B Non-Vacuity: Explicit quadratic hypersurface `heis5W25` in `Heis_3(𝔽_5)` realizes
    size 25 with zero progressive 3-APs. -/
theorem p2b_heisenberg_nonvacuity :
    countHeis5 heis5W25 = 25 ∧ Prog3APFree heis5Group (fun p => heis5W25 p = true) :=
  heis5_lower_25

/-- P4 Non-Vacuity: Explicit 12-vertex Paley clique `paleyW613` realizes `IsSqDiffFree 613`
    with cardinality 12 (`ω(P_{613}) = 12`). -/
theorem p4_paley613_nonvacuity :
    IsSqDiffFree 613 paleyW613 ∧ paleyW613.length = 12 :=
  exact_sarkozy_613.1

/-- P5 Non-Vacuity: `b = 2, j = 1` instantiates `all_dim_all_scale_shannon_beats_square`
    to `C_{17}^4` with `4913 > 4624 = (4 · 17)^2`. -/
theorem p5_shannon_c17_nonvacuity :
    HasCycleStrongPowIndep 17 4 4913 ∧ 4624 < 4913 := by
  have h := all_dim_all_scale_shannon_beats_square 2 1 (by decide) (by decide)
  exact ⟨h.1, h.2.2⟩

/-- P6 Non-Vacuity: The indicator of the 3-AP-free set `{0, 1, 3, 4} ⊆ [0, 5)` is `SAR3Feasible 5 1`
    with objective value `4`. -/
theorem p6_sar3_nonvacuity :
    let A : Nat → Bool := fun x => x == 0 || x == 1 || x == 3 || x == 4
    SAR3Feasible 5 1 (indDist A) ∧ saObj 5 (indDist A) = 4 := by
  dsimp only
  refine ⟨indicator_is_SAR3Feasible 5 _ ?_, by decide +kernel⟩
  intro a d hd ⟨h1, h2, h3⟩
  simp only [Bool.or_eq_true, beq_iff_eq] at h1 h2 h3
  omega

/-- P7 Non-Vacuity: `[5, 6, 9, 10]` is genuinely 3-AP-saturated on `[0, 16)`, and `[0, 1, 2, 3]`
    realizes the `d = 1, N = 4` Hilbert cube density hypothesis. -/
theorem p7_sat_and_hilbert_nonvacuity :
    IsKAPSatList 3 16 [5, 6, 9, 10] ∧
    HasHilbertCube (fun x => x ∈ ([0, 1, 2, 3] : List Nat)) 1 := by
  refine ⟨exact_sat3_double_jump_16_to_19.1.1, ?_⟩
  exact hilbert_cube_density_all_d 1 4 (by decide) [0, 1, 2, 3]
    (by decide) (by intro a ha; simp at ha; omega) (by decide)

end NonVacuity

/-! ## Section 3: Adversarial Falsification Tests (Deliberately Weakened / False Claims Refuted) -/

namespace AdversarialTests

/-- P2B Adversarial: No progressive 3-AP-free subset of `Heis_3(𝔽_5)` can attain size 26. -/
theorem heis5_no_size_26 :
    ¬ ∃ A : Heis5 → Bool, Prog3APFree heis5Group (fun p => A p = true) ∧ countHeis5 A = 26 := by
  rintro ⟨A, hfree, hcnt⟩
  have hle := heis_f5_prog3ap_exact_25.2 A hfree
  omega

/-- P4 Adversarial: `P_{613}` has no square-difference-free subset of size 13, and `P_{709}` has
    no square-difference-free subset of size 11. -/
theorem paley_613_and_709_tight :
    (¬ ∃ A : List Nat, IsSqDiffFree 613 A ∧ A.length = 13) ∧
    (¬ ∃ A : List Nat, IsSqDiffFree 709 A ∧ A.length = 11) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨A, hA, hlen⟩; have := exact_sarkozy_613.2 A hA; omega
  · rintro ⟨A, hA, hlen⟩; have := exact_sarkozy_709.2 A hA; omega

/-- P6 Adversarial: The pure 4-atom half-barrier witness `symHalfDist` fails Round-3 feasibility
    at `N = 17`, AND no `SAR3Feasible 17 D y` distribution can reach the `SA_R2(17)` value
    `8.2863237` (or `17/2 = 8.5`). -/
theorem sa_r3_strict_separation_and_beats_r2 :
    (¬ SAR3Feasible 17 6 symHalfDist) ∧
    (∀ {D : Int} {y : List Nat → Int}, SAR3Feasible 17 D y →
      10000000 * saObj 17 y < 82863237 * D) := by
  refine ⟨(pure_atom4_violates_ap2 17 (by decide)).2, fun {_ _} hF => ?_⟩
  have h1 := sa_r3_N17_strict_beat_sa_r2 hF
  have hD := hF.posD
  omega

/-- P7 Adversarial: Waiter–Client `take-odd` is strictly NON-MONOTONE (Waiter wins at `N = 5`
    and loses at `N = 6`!), and `N = 18` has no 3-AP-saturated set of size 5. -/
theorem waiter_client_nonmonotone_and_sat18_tight :
    WaiterWins true (List.range 5) [] ∧
    ¬ WaiterWins true (List.range 6) [] ∧
    (¬ ∃ A : List Nat, IsKAPSatList 3 18 A ∧ A.length = 5) := by
  refine ⟨(waiter_client_3ap_take_odd_all_N 5).mpr (Or.inl rfl), ?_, ?_⟩
  · intro h6
    rcases (waiter_client_3ap_take_odd_all_N 6).mp h6 with h | h | h <;> omega
  · rintro ⟨A, hsat, hlen⟩
    have := exact_sat3_double_jump_16_to_19.2.2.1.2 A hsat
    omega

end AdversarialTests

end Solution
