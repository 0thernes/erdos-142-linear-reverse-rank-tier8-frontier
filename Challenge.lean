/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Palomar-grade Problem Specification (`Challenge.lean`) for
`0thernes/erdos-142-linear-reverse-rank-tier8-frontier`.
Contains ONLY pure `Prop` definitions (`C1`–`C7`) — ZERO `sorry`, ZERO custom axioms —
discharged completely in `Solution.lean`.
-/
import LinearFrontier

namespace Challenge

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

/-- **Challenge C1 (Pillar 1 — Linear Reverse Analytic-to-Partition Rank for 3-Tensors):**
    Complete bilateral equivalence between analytic rank and slice/partition rank for
    every 3-tensor over every finite prime field `𝔽_p` (`p ≥ 2` prime): Lovett forward
    bound `≤ s` and Lampert linear reverse bound `≤ 9r + 8` (odd `p ≥ 3`) / `≤ 9r + 16` (`p = 2`). -/
def C1_LinearReverseRank3Tensor : Prop :=
  ∀ {p n1 n2 n3 : Nat} (hp : IsPrime p) (T : Tensor3 p n1 n2 n3),
    (∀ s : Nat, HasSliceRankLe (by have := hp.1; omega) T s →
      p ^ (n1 + n2) ≤ p ^ s * zeroSetCard (by have := hp.1; omega) T) ∧
    (∀ r : Nat, p ^ (n1 + n2) ≤ p ^ r * zeroSetCard (by have := hp.1; omega) T →
      HasSliceRankLe (by have := hp.1; omega) T (if 3 ≤ p then 9 * r + 8 else 9 * r + 16))

/-- **Challenge C2 (Pillars 2A & 2B — Non-Abelian Infinite Families & Exact `Heis_3(𝔽_5)`):**
    World-first exact progressive 3-AP-free extremal `r_3^{prog}(Heis_3(𝔽_5)) = 25` (`|G| = 125`),
    together with strict odd-cyclic half-barrier, dihedral progressive doubling, and dicyclic
    progressive characterization for all `m`. -/
def C2_HeisenbergF5AndNonAbelianFamilies : Prop :=
  ((countHeis5 heis5W25 = 25 ∧ Prog3APFree heis5Group (fun p => heis5W25 p = true)) ∧
   (∀ A : Heis5 → Bool, Prog3APFree heis5Group (fun p => A p = true) → countHeis5 A ≤ 25)) ∧
  (∀ m : Nat, 5 ≤ m → m % 2 = 1 → ∀ A : Fin m → Bool, Zm3APFree A → 2 * countFin A ≤ m - 1) ∧
  (∀ m : Nat, ∀ (hm : 3 ≤ m), ∀ A : Bool × Fin m → Bool,
    Prog3APFree (dihedralGroup m (by omega)) (fun x => A x = true) ↔
    Prog3APFree (zmGroup m (by omega)) (fun i => A (false, i) = true) ∧
    Prog3APFree (zmGroup m (by omega)) (fun i => A (true, i) = true)) ∧
  (∀ m : Nat, ∀ (hm : 2 ≤ m), ∀ A : Bool × Fin (2 * m) → Bool,
    Prog3APFree (dicyclicGroup m hm) (fun x => A x = true) ↔
    Prog3APFree (zmGroup (2 * m) (by omega)) (fun i => A (false, i) = true) ∧
    Prog3APFree (zmGroup (2 * m) (by omega)) (fun i => A (true, i) = true) ∧
    ((∃ j, A (true, j) = true) → NoAntipodal (fun i => A (false, i))) ∧
    ((∃ i, A (false, i) = true) → NoAntipodal (fun j => A (true, j))))

/-- **Challenge C3 (Pillar 3 — Tier-8 Rankin Sweep `k = 129..256` & All-Tier `> 86×` Infinite Beat):**
    Exact closed-form Rankin baseline for all `n ≥ 2`, all 128 Tier-8 lengths `k = 129..256`
    strictly beating both Rankin (1961) and O'Bryant (2011), and an unconditional `> 86×`
    beat in `C_k^n` for every tier `n ≥ 7` (`∀ k ≥ 65`). -/
def C3_Tier8Rankin254AndAllTier86x : Prop :=
  (∀ n : Nat, 2 ≤ n →
    tierPrefactor n * classicLogProd n = n ^ n * 2 ^ (n * (n - 1) / 2) ∧
    (tierPrefactor n * classicLogProd n) ^ 2 = (n ^ 2 * 2 ^ (n - 1)) ^ n) ∧
  ((stages1to5LogProdHi <ᵣ frac 11804 1000) ∧
   (stages1to5LogProdHi *ᵣ ofNat 86 <ᵣ ofNat 1024) ∧
   (tier8Pow8Hi (ofNat 1) <ᵣ pow (frac 518095 10000) 8) ∧
   (tier8Pow8Hi (frac 1 2) <ᵣ pow (frac 475095 10000) 8) ∧
   (pow (frac 905096 10000) 8 <ᵣ ofNat (tierPrefactor 8 * classicLogProd 8)) ∧
   (ofNat (tierPrefactor 8 * classicLogProd 8) <ᵣ pow (frac 905097 10000) 8) ∧
   (pow (frac 829977 10000) 8 <ᵣ ofNat (tierPrefactor 8 * classicLogProd 8) /ᵣ ofNat 2) ∧
   (ofNat (tierPrefactor 8 * classicLogProd 8) /ᵣ ofNat 2 <ᵣ pow (frac 829978 10000) 8) ∧
   ((List.range 128).all (fun i =>
     let k := 129 + i
     tier8CeilingTenThousandth k < 518100 &&
     tier8CeilingTenThousandth k * 10000 < 905096 * 5725) = true)) ∧
  (∀ n : Nat, 7 ≤ n → ofNat 86 *ᵣ tierNPowNHi n <ᵣ ofNat (tierPrefactor n * classicLogProd n))

/-- **Challenge C4 (Pillar 4 — Fourteen Consecutive Paley–Sárközy Primes `557..709`):**
    Exact square-difference-free extremals (`ω(P_p)`) for all 14 consecutive primes
    `p ≡ 1 (mod 4)` in `[557, 709]`, including world-first `ω(P_{613}) = 12` and
    shattering both the `p = 600` and `p = 700` barriers. -/
def C4_PaleySarkozy14Primes557to709 : Prop :=
  ((IsSqDiffFree 557 paleyW557 ∧ paleyW557.length = 11) ∧ ∀ A, IsSqDiffFree 557 A → A.length ≤ 11) ∧
  ((IsSqDiffFree 569 paleyW569 ∧ paleyW569.length = 9)  ∧ ∀ A, IsSqDiffFree 569 A → A.length ≤ 9)  ∧
  ((IsSqDiffFree 577 paleyW577 ∧ paleyW577.length = 10) ∧ ∀ A, IsSqDiffFree 577 A → A.length ≤ 10) ∧
  ((IsSqDiffFree 593 paleyW593 ∧ paleyW593.length = 11) ∧ ∀ A, IsSqDiffFree 593 A → A.length ≤ 11) ∧
  ((IsSqDiffFree 601 paleyW601 ∧ paleyW601.length = 11) ∧ ∀ A, IsSqDiffFree 601 A → A.length ≤ 11) ∧
  ((IsSqDiffFree 613 paleyW613 ∧ paleyW613.length = 12) ∧ ∀ A, IsSqDiffFree 613 A → A.length ≤ 12) ∧
  ((IsSqDiffFree 617 paleyW617 ∧ paleyW617.length = 11) ∧ ∀ A, IsSqDiffFree 617 A → A.length ≤ 11) ∧
  ((IsSqDiffFree 641 paleyW641 ∧ paleyW641.length = 11) ∧ ∀ A, IsSqDiffFree 641 A → A.length ≤ 11) ∧
  ((IsSqDiffFree 653 paleyW653 ∧ paleyW653.length = 11) ∧ ∀ A, IsSqDiffFree 653 A → A.length ≤ 11) ∧
  ((IsSqDiffFree 661 paleyW661 ∧ paleyW661.length = 11) ∧ ∀ A, IsSqDiffFree 661 A → A.length ≤ 11) ∧
  ((IsSqDiffFree 673 paleyW673 ∧ paleyW673.length = 11) ∧ ∀ A, IsSqDiffFree 673 A → A.length ≤ 11) ∧
  ((IsSqDiffFree 677 paleyW677 ∧ paleyW677.length = 11) ∧ ∀ A, IsSqDiffFree 677 A → A.length ≤ 11) ∧
  ((IsSqDiffFree 701 paleyW701 ∧ paleyW701.length = 10) ∧ ∀ A, IsSqDiffFree 701 A → A.length ≤ 10) ∧
  ((IsSqDiffFree 709 paleyW709 ∧ paleyW709.length = 10) ∧ ∀ A, IsSqDiffFree 709 A → A.length ≤ 10)

/-- **Challenge C5 (Pillar 5 — All-Even-Dimension All-Scale Infinite Shannon Packing & `C_69..C_101`):**
    Two-parameter infinite Shannon capacity theorem strictly beating the square baseline
    for every even dimension `D = 2b` (`b ≥ 2`) and every scale `n = 16j + 1` (`j ≥ 1`),
    plus 7 new `D = 8` odd-cycle records `C_69, C_73, C_77, C_85, C_89, C_93, C_101`. -/
def C5_AllDimShannonInfiniteAndC101 : Prop :=
  (∀ b j : Nat, 2 ≤ b → 1 ≤ j →
    let n := 16 * j + 1
    let N := j * (4 * j) ^ (b - 2) * n ^ (b + 1)
    HasCycleStrongPowIndep n (2 * b) N ∧
    N = (4 * j * n) ^ b + j * (4 * j) ^ (b - 2) * n ^ b ∧
    (4 * j * n) ^ b < N) ∧
  (HasCycleStrongPowIndep 69  8 (85895  * 69  ^ 4) ∧
   HasCycleStrongPowIndep 73  8 (107650 * 73  ^ 4) ∧
   HasCycleStrongPowIndep 77  8 (133416 * 77  ^ 4) ∧
   HasCycleStrongPowIndep 85  8 (198991 * 85  ^ 4) ∧
   HasCycleStrongPowIndep 89  8 (239356 * 89  ^ 4) ∧
   HasCycleStrongPowIndep 93  8 (285402 * 93  ^ 4) ∧
   HasCycleStrongPowIndep 101 8 (397546 * 101 ^ 4))

/-- **Challenge C6 (Pillar 6 — Sherali–Adams Round-3 Polytope Separation & `SA_R3(17) < SA_R2(17)`):**
    Soundness of `SAR3Feasible`, unconditional all-`N` pure 4-atom barrier achieving `N/2`,
    strict polytope separation `SA_R3 ⊊ PureAtom4` for all `N ≥ 5`, exact integer dual proof
    `SA_R3(17) ≤ 10350149 / 1250000 = 8.28011920 < SA_R2(17)`, and all-`N` asymptotic subadditivity. -/
def C6_SheraliAdamsR3Separation : Prop :=
  (∀ (N : Nat) (A : Nat → Bool),
    (∀ a d, 0 < d → ¬ (A a = true ∧ A (a + d) = true ∧ A (a + 2 * d) = true)) →
    SAR3Feasible N 1 (indDist A)) ∧
  (∀ N : Nat, PureAtom4Feasible N 6 symHalfDist ∧ 2 * saObj N symHalfDist = 6 * (N : Int)) ∧
  (∀ N : Nat, 5 ≤ N → ap2Val symHalfDist 0 1 2 3 4 3 = -1 ∧ ¬ SAR3Feasible N 6 symHalfDist) ∧
  (∀ {D : Int} {y : List Nat → Int}, SAR3Feasible 17 D y → 1250000 * saObj 17 y ≤ 10350149 * D) ∧
  (∀ (N : Nat) {D : Int} {y : List Nat → Int}, SAR3Feasible N D y →
    1250000 * saObj N y ≤ (10350149 * ((N / 17 : Nat) : Int) + 1250000 * ((N % 17 : Nat) : Int)) * D)

/-- **Challenge C7 (Pillar 7 — Waiter–Client Non-Monotone Thresholds, All-`k` Saturation, & Hilbert `d`-Cubes):**
    Complete all-`N` Waiter–Client 3-AP classifications for both discard-odd (`↔ 8 ≤ N`) and
    take-odd (`↔ N = 5 ∨ N = 7 ∨ 8 ≤ N`) conventions, unconditional all-`k ≥ 3` quadratic
    saturation lower bound `2N + (k - 2)|A| ≤ k|A|^2`, exact double-jump `s_3(16..19) = 4, 5, 6, 6`,
    and quantitative Hilbert affine `d`-cube density theorem for all `d` and all `N ≥ 1`. -/
def C7_WaiterClientAllKSatAndHilbertCube : Prop :=
  (∀ N : Nat, WaiterWins false (List.range N) [] ↔ 8 ≤ N) ∧
  (∀ N : Nat, WaiterWins true (List.range N) [] ↔ (N = 5 ∨ N = 7 ∨ 8 ≤ N)) ∧
  (∀ (k N : Nat) (A : List Nat), 3 ≤ k → IsKAPSatList k N A →
    2 * N + (k - 2) * A.length ≤ k * (A.length * A.length)) ∧
  ((IsKAPSatList 3 16 [5, 6, 9, 10] ∧ ∀ A, IsKAPSatList 3 16 A → 4 ≤ A.length) ∧
   (IsKAPSatList 3 17 [0, 6, 7, 10, 11] ∧ ∀ A, IsKAPSatList 3 17 A → 5 ≤ A.length) ∧
   (IsKAPSatList 3 18 [0, 1, 3, 7, 8, 10] ∧ ∀ A, IsKAPSatList 3 18 A → 6 ≤ A.length) ∧
   (IsKAPSatList 3 19 [0, 1, 3, 7, 16, 17] ∧ ∀ A, IsKAPSatList 3 19 A → 6 ≤ A.length)) ∧
  (∀ (d N : Nat), 1 ≤ N → ∀ (A : List Nat), A.Nodup → (∀ a ∈ A, a < N) →
    (4 * N) ^ (2 ^ d - 1) ≤ A.length ^ (2 ^ d) → HasHilbertCube (fun x => x ∈ A) d)

end Challenge
