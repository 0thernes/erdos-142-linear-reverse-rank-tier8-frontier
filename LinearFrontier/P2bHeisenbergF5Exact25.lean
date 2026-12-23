/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 2B: WORLD-FIRST EXACT 3-AP-FREE NUMBER IN THE HEISENBERG GROUP `Heis_3(𝔽_5)` (`|G| = 125`):
  `r_3^{prog}(Heis_3(𝔽_5)) = 25`!

Architecture (Zero Mathlib, Zero `sorry`, Zero `admit`, Zero `native_decide`, `autoImplicit = false`):
1. Explicit group `Heis_3(𝔽_5)` on `Fin 5 × Fin 5 × Fin 5` with `(x1,y1,z1)*(x2,y2,z2) = (x1+x2, y1+y2, z1+z2+x1*y2)`.
2. Explicit algebraic 25-point lower-bound witness `W25 = {(x, y, x^2 + 3xy + 2y^2 mod 5)}`,
   proved `Prog3APFree` via exact quadratic second-difference elimination.
3. Complete classification of 6-point 3-AP-free capsets in `𝔽_5^2`:
   - 3-line affine-independence lemma (any 3 distinct points of a 3-AP-free set in `𝔽_5^2` are non-collinear);
   - 264-node pure-kernel DFS pinning `{(0,0), (0,1), (1,0)}` proving `r_3(𝔽_5^2) ≤ 6` and producing all 10 seeds;
   - `GL(2,5)` 3-generator closure (`E1, E2, E3`) of the 40 translation-orbit representatives `f52Reps1`,
     certifying that EVERY 6-point capset in `𝔽_5^2`:
       (a) has at least one empty column `∃ y0, ∀ z, (y0, z) ∉ S`,
       (b) maps by translation into `f52Reps1` (40 masks), and
       (c) maps by the `Heis_3(𝔽_5)` coset-stabilizer `G0` into `f52Reps0` (4 masks).
4. Exact 5-automorphism toolkit on `Heis_3(𝔽_5)` (`heis5FoilMap`, `heis5ScaleX`, `heis5ScaleYZ`,
   `heis5ShearY`, `heis5Psi`) + left shifts.
5. **Case 1** (some maximal abelian foliation has `≥ 2` fibers of size 6):
   orbit reduction onto `f52Reps0 × f52Reps1` (160 pairs) + 1-level pure-kernel survivor refutation
   (140 immediate popcount kills + 20 1-level `C_2` subset kills ⇒ `|A| ≤ 25`!).
6. **Case 2** (all 6 maximal abelian foliations have `≤ 1` fiber of size 6):
   5-line double-counting kill-shot through the empty column `V = {(0, y0, z)}` of `A ∩ C_0`:
   `25 ≤ ∑_{m=0}^4 |A ∩ L_m| = (|A| - 6) + 5 · 0 = 20`, contradiction!
7. **Master Crown `heis_f5_prog3ap_exact_25`:** `r_3^{prog}(Heis_3(𝔽_5)) = 25`.
-/
import LinearFrontier.P2aNonAbelianInfiniteAndGroups30

namespace LinearFrontier.P2bHeisenbergF5

open LinearFrontier.P2NonAbelian

/-! ### Part 1: The Finite Heisenberg Group `Heis_3(𝔽_5)` (`|G| = 125`) -/

abbrev Heis5 := Fin 5 × Fin 5 × Fin 5

private theorem mod5_add_left (a b : Nat) : (a % 5 + b) % 5 = (a + b) % 5 := by
  rw [Nat.add_mod (a % 5), Nat.mod_mod, ← Nat.add_mod]

private theorem mod5_add_right (a b : Nat) : (a + b % 5) % 5 = (a + b) % 5 := by
  rw [Nat.add_mod a (b % 5), Nat.mod_mod, ← Nat.add_mod]

private theorem mod5_mul_left (a b : Nat) : (a % 5 * b) % 5 = (a * b) % 5 := by
  rw [Nat.mul_mod (a % 5), Nat.mod_mod, ← Nat.mul_mod]

private theorem mod5_mul_right (a b : Nat) : (a * (b % 5)) % 5 = (a * b) % 5 := by
  rw [Nat.mul_mod a (b % 5), Nat.mod_mod, ← Nat.mul_mod]

private def inv5 (x : Nat) : Nat :=
  match x with | 1 => 1 | 2 => 3 | 3 => 2 | _ => 4

private theorem mod5_add_both (a b : Nat) : (a % 5 + b % 5) % 5 = (a + b) % 5 :=
  (Nat.add_mod a b 5).symm

private theorem mod5_add_left2 (a b c : Nat) : (a % 5 + b + c) % 5 = (a + b + c) % 5 := by
  omega

private theorem mod5_add_both_left (a b c : Nat) : (a % 5 + b % 5 + c) % 5 = (a + b + c) % 5 := by
  omega

private theorem mod5_add_three (a b c : Nat) :
    (a % 5 + b + c % 5) % 5 = (a + b + c) % 5 := by
  omega

private theorem heis5G0_lin_inv_check :
    ([1, 2, 3, 4] : List Nat).all (fun v =>
      let vi := inv5 v
      (List.range 5).all (fun t =>
        let ti := (vi * ((5 - t) * vi % 5)) % 5
        (List.range 5).all (fun y => (List.range 5).all (fun z =>
          ((vi * ((v * y) % 5)) % 5 == y) &&
          ((vi * ((v * z + t * y) % 5) + ti * ((v * y) % 5)) % 5 == z) &&
          ((v * ((vi * y) % 5)) % 5 == y) &&
          ((v * ((vi * z + ti * y) % 5) + t * ((vi * y) % 5)) % 5 == z))))) = true := by
  decide +kernel

private theorem heis5_z_assoc (ax bx by_ cy az bz cz : Nat) :
    ((az + bz + ax * by_) % 5 + cz + (ax + bx) % 5 * cy) % 5 =
    (az + (bz + cz + bx * cy) % 5 + ax * ((by_ + cy) % 5)) % 5 := by
  have hL : ((az + bz + ax * by_) % 5 + cz + (ax + bx) % 5 * cy) % 5 =
      ((az + bz + ax * by_) % 5 + cz + ((ax + bx) * cy) % 5) % 5 := by
    rw [Nat.add_mod ((az + bz + ax * by_) % 5 + cz), mod5_mul_left, ← Nat.add_mod ((az + bz + ax * by_) % 5 + cz) ((ax + bx) * cy)]
    rw [mod5_add_right]
  have hR : (az + (bz + cz + bx * cy) % 5 + ax * ((by_ + cy) % 5)) % 5 =
      ((bz + cz + bx * cy) % 5 + az + (ax * (by_ + cy)) % 5) % 5 := by
    rw [Nat.add_comm az ((bz + cz + bx * cy) % 5), Nat.add_mod ((bz + cz + bx * cy) % 5 + az), mod5_mul_right,
        ← Nat.add_mod ((bz + cz + bx * cy) % 5 + az) (ax * (by_ + cy)), mod5_add_right]
  rw [hL, hR, mod5_add_three, mod5_add_three, Nat.add_mul, Nat.mul_add]
  congr 1; ac_rfl

private theorem heis5_inv_left_check :
    (List.range 5).all (fun x =>
      (List.range 5).all (fun y =>
        (List.range 5).all (fun z =>
          ((5 - z + x * y) % 5 + z + (5 - x) % 5 * y) % 5 == 0))) = true := by
  decide +kernel

private theorem heis5_inv_left_z {x y z : Nat} (hx : x < 5) (hy : y < 5) (hz : z < 5) :
    ((5 - z + x * y) % 5 + z + (5 - x) % 5 * y) % 5 = 0 := by
  have h1 := List.all_eq_true.mp heis5_inv_left_check x (List.mem_range.mpr hx)
  have h2 := List.all_eq_true.mp h1 y (List.mem_range.mpr hy)
  have h3 := List.all_eq_true.mp h2 z (List.mem_range.mpr hz)
  exact beq_iff_eq.mp h3

def heis5Group : FinGroup Heis5 where
  mul a b :=
    (⟨(a.1.val + b.1.val) % 5, Nat.mod_lt _ (by decide)⟩,
     ⟨(a.2.1.val + b.2.1.val) % 5, Nat.mod_lt _ (by decide)⟩,
     ⟨(a.2.2.val + b.2.2.val + a.1.val * b.2.1.val) % 5, Nat.mod_lt _ (by decide)⟩)
  one := (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)
  inv a :=
    (⟨(5 - a.1.val) % 5, Nat.mod_lt _ (by decide)⟩,
     ⟨(5 - a.2.1.val) % 5, Nat.mod_lt _ (by decide)⟩,
     ⟨(5 - a.2.2.val + a.1.val * a.2.1.val) % 5, Nat.mod_lt _ (by decide)⟩)
  mul_assoc a b c := by
    apply Prod.ext
    · apply Fin.ext; dsimp only; rw [mod5_add_left, mod5_add_right, Nat.add_assoc]
    · apply Prod.ext
      · apply Fin.ext; dsimp only; rw [mod5_add_left, mod5_add_right, Nat.add_assoc]
      · apply Fin.ext; exact heis5_z_assoc a.1.val b.1.val b.2.1.val c.2.1.val a.2.2.val b.2.2.val c.2.2.val
  mul_one a := by
    apply Prod.ext
    · apply Fin.ext; dsimp only; simp [Nat.mod_eq_of_lt a.1.isLt]
    · apply Prod.ext
      · apply Fin.ext; dsimp only; simp [Nat.mod_eq_of_lt a.2.1.isLt]
      · apply Fin.ext; dsimp only; simp [Nat.mod_eq_of_lt a.2.2.isLt]
  one_mul a := by
    apply Prod.ext
    · apply Fin.ext; dsimp only; simp [Nat.mod_eq_of_lt a.1.isLt]
    · apply Prod.ext
      · apply Fin.ext; dsimp only; simp [Nat.mod_eq_of_lt a.2.1.isLt]
      · apply Fin.ext; dsimp only; simp [Nat.mod_eq_of_lt a.2.2.isLt]
  mul_left_inv a := by
    apply Prod.ext
    · apply Fin.ext; dsimp only; have := a.1.isLt; omega
    · apply Prod.ext
      · apply Fin.ext; dsimp only; have := a.2.1.isLt; omega
      · apply Fin.ext; exact heis5_inv_left_z a.1.isLt a.2.1.isLt a.2.2.isLt

/-! ### Part 2: Counting & 25-Bit Mask Infrastructure on `𝔽_5^2` and `Heis_3(𝔽_5)` -/

def countF52 (S : Fin 5 → Fin 5 → Bool) : Nat :=
  ((List.finRange 5).map fun y => ((List.finRange 5).map fun z => if S y z then 1 else 0).sum).sum

def countHeis5 (A : Heis5 → Bool) : Nat :=
  ((List.finRange 5).map fun x => countF52 (fun y z => A (x, y, z))).sum

def maskF52 (S : Fin 5 → Fin 5 → Bool) : Nat :=
  (List.range 25).foldl (fun acc i =>
    if S ⟨(i % 25) / 5, by omega⟩ ⟨i % 5, Nat.mod_lt _ (by decide)⟩ then acc ||| (1 <<< i) else acc) 0

private theorem f52_fold_lt (S : Fin 5 → Fin 5 → Bool) :
    ∀ (L : List Nat) (acc : Nat), (∀ i ∈ L, i < 25) → acc < 2 ^ 25 →
      (L.foldl (fun a i => if S ⟨(i % 25) / 5, by omega⟩ ⟨i % 5, Nat.mod_lt _ (by decide)⟩ then a ||| (1 <<< i) else a) acc) < 2 ^ 25 := by
  intro L; induction L with
  | nil => intro acc _ h; exact h
  | cons x xs ih =>
    intro acc hlt hacc
    simp only [List.foldl_cons]
    apply ih _ (fun i hi => hlt i (List.mem_cons_of_mem x hi))
    split
    · exact Nat.or_lt_two_pow hacc (by
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.pow_lt_pow_right (by decide) (hlt x (List.mem_cons_self ..)))
    · exact hacc

theorem maskF52_lt (S : Fin 5 → Fin 5 → Bool) : maskF52 S < 2 ^ 25 :=
  f52_fold_lt S (List.range 25) 0 (fun i hi => List.mem_range.mp hi) (by decide)

theorem maskF52_testBit (S : Fin 5 → Fin 5 → Bool) (y z : Fin 5) :
    (maskF52 S).testBit (5 * y.val + z.val) = S y z := by
  let k := 5 * y.val + z.val
  have hk : k < 25 := by have := y.isLt; have := z.isLt; omega
  have hbit : ∀ (L : List Nat) (acc : Nat), (∀ i ∈ L, i < 25) →
      ((L.foldl (fun a i => if S ⟨(i % 25) / 5, by omega⟩ ⟨i % 5, Nat.mod_lt _ (by decide)⟩ then a ||| (1 <<< i) else a) acc).testBit k = true ↔
      acc.testBit k = true ∨ (k ∈ L ∧ S y z = true)) := by
    intro L; induction L with
    | nil => intro acc _; simp
    | cons x xs ih =>
      intro acc hlt
      simp only [List.foldl_cons, ih _ (fun i hi => hlt i (List.mem_cons_of_mem x hi))]
      have hx : x < 25 := hlt x (List.mem_cons_self ..)
      constructor
      · rintro (h1 | ⟨hmem, hS⟩)
        · cases hSx : S ⟨(x % 25) / 5, by omega⟩ ⟨x % 5, Nat.mod_lt _ (by decide)⟩ with
          | false => simp only [hSx, Bool.false_eq_true, ↓reduceIte] at h1; exact Or.inl h1
          | true =>
            simp only [hSx, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true] at h1
            rcases h1 with ha | hb
            · exact Or.inl ha
            · right
              simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hb
              have hkx : k = x := by
                cases hd : k - x with
                | zero => omega
                | succ r =>
                  have h2 := hb.2; rw [hd, Nat.testBit_succ] at h2
                  change (0 : Nat).testBit r = true at h2
                  rw [Nat.zero_testBit] at h2; exact Bool.noConfusion h2
              have hyx : (⟨(x % 25) / 5, by omega⟩ : Fin 5) = y := Fin.ext (by dsimp only; dsimp only [k] at hkx; have := y.isLt; have := z.isLt; omega)
              have hzx : (⟨x % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = z := Fin.ext (by dsimp only; dsimp only [k] at hkx; have := y.isLt; have := z.isLt; omega)
              rw [hyx, hzx] at hSx
              exact ⟨hkx ▸ List.mem_cons_self .., hSx⟩
        · exact Or.inr ⟨List.mem_cons_of_mem x hmem, hS⟩
      · rintro (ha | ⟨hmem, hS⟩)
        · left; cases hSx : S ⟨(x % 25) / 5, by omega⟩ ⟨x % 5, Nat.mod_lt _ (by decide)⟩ <;> simp [Nat.testBit_or, ha]
        · rcases List.mem_cons.mp hmem with rfl | hxs
          · left
            have hyk : (⟨(k % 25) / 5, by omega⟩ : Fin 5) = y := Fin.ext (by dsimp only [k]; have := z.isLt; omega)
            have hzk : (⟨k % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = z := Fin.ext (by dsimp only [k]; have := z.isLt; omega)
            rw [hyk, hzk, hS]; simp [Nat.testBit_or, Nat.testBit_shiftLeft]
          · exact Or.inr ⟨hxs, hS⟩
  have hiff := hbit (List.range 25) 0 (fun i hi => List.mem_range.mp hi)
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range.mpr hk, true_and] at hiff
  unfold maskF52
  cases hL : ((List.range 25).foldl (fun a i => if S ⟨(i % 25) / 5, by omega⟩ ⟨i % 5, Nat.mod_lt _ (by decide)⟩ then a ||| (1 <<< i) else a) 0).testBit k <;>
  cases hR : S y z
  · rfl
  · exact absurd (hiff.mpr hR) (by rw [hL]; decide)
  · exact absurd (hiff.mp hL) (by rw [hR]; decide)
  · rfl

theorem popN_le_of_bits (k M1 M2 : Nat)
    (hsub : ∀ i < k, M1.testBit i = true → M2.testBit i = true) :
    popN k M1 ≤ popN k M2 := by
  induction k with
  | zero => simp [popN]
  | succ k ih =>
    simp only [popN]
    have h1 := ih (fun i hi => hsub i (by omega))
    cases hb : M1.testBit k with
    | false => simp; omega
    | true => simp [hsub k (by omega) hb]; omega

private theorem popN_eq_sum_range (M : Nat) :
    ∀ k : Nat, popN k M = ((List.range k).map fun i => if M.testBit i then 1 else 0).sum := by
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    simp only [popN, ih, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
    cases M.testBit k <;> simp <;> omega

private theorem list_map_finRange_val (n : Nat) :
    (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

private theorem range_five_sum (F : Nat → Nat) :
    ∀ n : Nat, ((List.range (5 * n)).map F).sum =
      ((List.range n).map fun a => ((List.range 5).map fun b => F (5 * a + b)).sum).sum := by
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    have hstep : List.range (5 * (n + 1)) = List.range (5 * n) ++ [5*n, 5*n+1, 5*n+2, 5*n+3, 5*n+4] := by
      have h5 : 5 * (n + 1) = ((((5 * n + 1) + 1) + 1) + 1) + 1 := by omega
      rw [h5, List.range_succ, List.range_succ, List.range_succ, List.range_succ, List.range_succ]
      simp only [List.append_assoc]; rfl
    rw [hstep, List.map_append, List.sum_append, ih]
    have hr1 : List.range (n + 1) = List.range n ++ [n] := List.range_succ
    conv => rhs; arg 1; arg 2; rw [hr1]
    rw [List.map_append, List.sum_append]
    have hr5 : List.range 5 = [0, 1, 2, 3, 4] := by decide
    simp only [hr5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

theorem popN_25_maskF52 (S : Fin 5 → Fin 5 → Bool) :
    popN 25 (maskF52 S) = countF52 S := by
  rw [popN_eq_sum_range, show (25 : Nat) = 5 * 5 by rfl, range_five_sum]
  unfold countF52
  have hfin5 : ∀ (f : Fin 5 → Nat), ((List.finRange 5).map f).sum =
      ((List.range 5).map fun i => if h : i < 5 then f ⟨i, h⟩ else 0).sum := by
    intro f
    have hgen : ∀ (L : List (Fin 5)), L.map f = (L.map Fin.val).map (fun i => if h : i < 5 then f ⟨i, h⟩ else 0) := by
      intro L; induction L with | nil => rfl | cons a t ih => simp [List.map_cons, a.isLt, ih]
    rw [hgen (List.finRange 5), list_map_finRange_val]
  rw [hfin5]
  congr 1; apply List.map_congr_left; intro y hy
  have hylt : y < 5 := List.mem_range.mp hy
  simp only [hylt, ↓reduceDIte]
  rw [hfin5]
  congr 1; apply List.map_congr_left; intro z hz
  have hzlt : z < 5 := List.mem_range.mp hz
  simp only [hzlt, ↓reduceDIte]
  rw [maskF52_testBit S ⟨y, hylt⟩ ⟨z, hzlt⟩]

theorem countF52_bijection (S T : Fin 5 → Fin 5 → Bool) (f g : Fin 5 × Fin 5 → Fin 5 × Fin 5)
    (hinv1 : ∀ p, g (f p) = p) (hinv2 : ∀ q, f (g q) = q)
    (hrel : ∀ p, S p.1 p.2 = T (f p).1 (f p).2) :
    countF52 S = countF52 T := by
  let S25 : Fin 25 → Bool := fun i => S ⟨i.val / 5, by omega⟩ ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩
  let T25 : Fin 25 → Bool := fun i => T ⟨i.val / 5, by omega⟩ ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩
  have hlink : ∀ (U : Fin 5 → Fin 5 → Bool),
      countF52 U = countFin (fun i : Fin 25 => U ⟨i.val / 5, by omega⟩ ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩) := by
    intro U; rw [← popN_25_maskF52 U, countFin_eq_sum_ite, popN_eq_sum_range]
    have hmap : ∀ (L : List (Fin 25)),
        (L.map fun i => if U ⟨i.val / 5, by omega⟩ ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩ then 1 else 0) =
        ((L.map Fin.val).map fun k => if (maskF52 U).testBit k then 1 else 0) := by
      intro L; induction L with
      | nil => rfl
      | cons a t ih =>
        simp only [List.map_cons, ih]; congr 1
        have heq : 5 * (a.val / 5) + a.val % 5 = a.val := Nat.div_add_mod a.val 5
        have htb := maskF52_testBit U ⟨a.val / 5, by omega⟩ ⟨a.val % 5, Nat.mod_lt _ (by decide)⟩
        dsimp only at htb; rw [heq] at htb; rw [htb]
    rw [hmap (List.finRange 25), list_map_finRange_val]
  rw [hlink S, hlink T]
  let f25 : Fin 25 → Fin 25 := fun i =>
    let q := f (⟨i.val / 5, by omega⟩, ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩)
    ⟨5 * q.1.val + q.2.val, by have := q.1.isLt; have := q.2.isLt; omega⟩
  let g25 : Fin 25 → Fin 25 := fun j =>
    let p := g (⟨j.val / 5, by omega⟩, ⟨j.val % 5, Nat.mod_lt _ (by decide)⟩)
    ⟨5 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
  have hfg : ∀ i : Fin 25, g25 (f25 i) = i := by
    intro i; apply Fin.ext; dsimp only [f25, g25]
    let p0 : Fin 5 × Fin 5 := (⟨i.val / 5, by omega⟩, ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩)
    have hq : (⟨(5 * (f p0).1.val + (f p0).2.val) / 5, by omega⟩, ⟨(5 * (f p0).1.val + (f p0).2.val) % 5, Nat.mod_lt _ (by decide)⟩) = f p0 := by
      apply Prod.ext
      · apply Fin.ext; dsimp only; have := (f p0).2.isLt; omega
      · apply Fin.ext; dsimp only; have := (f p0).2.isLt; omega
    rw [hq, hinv1 p0]; dsimp only [p0]; omega
  have hgf : ∀ j : Fin 25, f25 (g25 j) = j := by
    intro j; apply Fin.ext; dsimp only [f25, g25]
    let q0 : Fin 5 × Fin 5 := (⟨j.val / 5, by omega⟩, ⟨j.val % 5, Nat.mod_lt _ (by decide)⟩)
    have hp : (⟨(5 * (g q0).1.val + (g q0).2.val) / 5, by omega⟩, ⟨(5 * (g q0).1.val + (g q0).2.val) % 5, Nat.mod_lt _ (by decide)⟩) = g q0 := by
      apply Prod.ext
      · apply Fin.ext; dsimp only; have := (g q0).2.isLt; omega
      · apply Fin.ext; dsimp only; have := (g q0).2.isLt; omega
    rw [hp, hinv2 q0]; dsimp only [q0]; omega
  apply countFin_bijection S25 T25 f25
    (fun a b hab => by have := congrArg g25 hab; rw [hfg, hfg] at this; exact this)
    (fun y => ⟨g25 y, hgf y⟩)
    (fun i => by
      dsimp only [S25, T25, f25]
      let p0 : Fin 5 × Fin 5 := (⟨i.val / 5, by omega⟩, ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩)
      have h1 : (⟨(5 * (f p0).1.val + (f p0).2.val) / 5, by omega⟩ : Fin 5) = (f p0).1 := by
        apply Fin.ext; dsimp only; have := (f p0).2.isLt; omega
      have h2 : (⟨(5 * (f p0).1.val + (f p0).2.val) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = (f p0).2 := by
        apply Fin.ext; dsimp only; have := (f p0).2.isLt; omega
      rw [h1, h2]; exact hrel p0)

theorem countHeis5_bijection (A B : Heis5 → Bool) (f g : Heis5 → Heis5)
    (hinv1 : ∀ p, g (f p) = p) (hinv2 : ∀ q, f (g q) = q)
    (hrel : ∀ p, A p = B (f p)) :
    countHeis5 A = countHeis5 B := by
  let enc : Heis5 → Fin 125 := fun p =>
    ⟨25 * p.1.val + 5 * p.2.1.val + p.2.2.val, by have := p.1.isLt; have := p.2.1.isLt; have := p.2.2.isLt; omega⟩
  let dec : Fin 125 → Heis5 := fun i =>
    (⟨i.val / 25, by omega⟩, ⟨(i.val / 5) % 5, Nat.mod_lt _ (by decide)⟩, ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩)
  have hed : ∀ p, dec (enc p) = p := by
    intro p; apply Prod.ext
    · apply Fin.ext; dsimp only [enc, dec]; have := p.2.1.isLt; have := p.2.2.isLt; omega
    · apply Prod.ext
      · apply Fin.ext; dsimp only [enc, dec]; have := p.1.isLt; have := p.2.1.isLt; have := p.2.2.isLt; omega
      · apply Fin.ext; dsimp only [enc, dec]; have := p.2.2.isLt; omega
  have hde : ∀ i, enc (dec i) = i := by
    intro i; apply Fin.ext; dsimp only [enc, dec]; have := i.isLt; omega
  have hcnt : ∀ (C : Heis5 → Bool), countHeis5 C = countFin (fun i : Fin 125 => C (dec i)) := by
    intro C; rw [countFin_eq_sum_ite]
    unfold countHeis5 countF52
    have hsum125 : ((List.finRange 125).map fun i => if C (dec i) then 1 else 0).sum =
        ((List.range 125).map fun k => if h : k < 125 then (if C (dec ⟨k, h⟩) then 1 else 0) else 0).sum := by
      have hgen : ∀ (L : List (Fin 125)), (L.map fun i => if C (dec i) then 1 else 0) =
          ((L.map Fin.val).map fun k => if h : k < 125 then (if C (dec ⟨k, h⟩) then 1 else 0) else 0) := by
        intro L; induction L with | nil => rfl | cons a t ih => simp [List.map_cons, a.isLt, ih]
      rw [hgen (List.finRange 125), list_map_finRange_val]
    rw [hsum125]
    change _ = ((List.range (5 * 25)).map fun k => if h : k < 125 then (if C (dec ⟨k, h⟩) then 1 else 0) else 0).sum
    rw [range_five_sum]
    change _ = ((List.range (5 * 5)).map _).sum
    rw [range_five_sum]
    have hfin5 : ∀ (F : Fin 5 → Nat), ((List.finRange 5).map F).sum =
        ((List.range 5).map fun i => if h : i < 5 then F ⟨i, h⟩ else 0).sum := by
      intro F
      have hgen : ∀ (L : List (Fin 5)), L.map F = (L.map Fin.val).map (fun i => if h : i < 5 then F ⟨i, h⟩ else 0) := by
        intro L; induction L with | nil => rfl | cons a t ih => simp [List.map_cons, a.isLt, ih]
      rw [hgen (List.finRange 5), list_map_finRange_val]
    rw [hfin5]
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    have hx5 := List.mem_range.mp hx
    simp only [hx5, ↓reduceDIte]; rw [hfin5]
    refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
    have hy5 := List.mem_range.mp hy
    simp only [hy5, ↓reduceDIte]; rw [hfin5]
    refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
    have hz5 := List.mem_range.mp hz
    have h125 : 5 * (5 * x + y) + z < 125 := by omega
    simp only [hz5, h125, ↓reduceDIte]
    have hdec : dec ⟨5 * (5 * x + y) + z, h125⟩ = (⟨x, hx5⟩, ⟨y, hy5⟩, ⟨z, hz5⟩) := by
      apply Prod.ext
      · apply Fin.ext; dsimp only [dec]; omega
      · apply Prod.ext
        · apply Fin.ext; dsimp only [dec]; omega
        · apply Fin.ext; dsimp only [dec]; omega
    rw [hdec]
  rw [hcnt A, hcnt B]
  apply countFin_bijection _ _ (fun i => enc (f (dec i)))
    (fun a b hab => by
      have := congrArg (fun j => enc (g (dec j))) hab
      rw [hed, hed, hinv1, hinv1, hde, hde] at this; exact this)
    (fun y => ⟨enc (g (dec y)), by rw [hed, hinv2, hde]⟩)
    (fun i => by rw [hed]; exact hrel (dec i))

/-! ### Part 3: Explicit 25-Point Lower Bound Witness `heis5W25` -/

def heis5Q (x y : Nat) : Nat := (x * x + 3 * x * y + 2 * y * y) % 5

def heis5W25 (p : Heis5) : Bool :=
  p.2.2.val == heis5Q p.1.val p.2.1.val

private theorem heis5Q_no_ap_check :
    (List.range 5).all (fun gx =>
      (List.range 5).all (fun gy =>
        (List.range 5).all (fun hx =>
          (List.range 5).all (fun hy =>
            if hx == 0 && hy == 0 then true
            else (heis5Q gx gy + heis5Q ((gx + 2 * hx) % 5) ((gy + 2 * hy) % 5)) % 5 !=
                 (2 * heis5Q ((gx + hx) % 5) ((gy + hy) % 5) + hx * hy) % 5)))) = true := by
  decide +kernel

theorem heis5_lower_25 :
    countHeis5 heis5W25 = 25 ∧ Prog3APFree heis5Group (fun p => heis5W25 p = true) := by
  refine ⟨by decide +kernel, ?_⟩
  intro g h hne hg hgh hgh2
  simp only [heis5W25, beq_iff_eq] at hg hgh hgh2
  dsimp only [heis5Group] at hgh hgh2
  have h1x : (g.1.val + h.1.val) % 5 = (g.1.val + h.1.val) % 5 := rfl
  by_cases hxy0 : h.1.val = 0 ∧ h.2.1.val = 0
  · rcases hxy0 with ⟨hx0, hy0⟩
    rw [hx0, hy0, Nat.add_zero, Nat.add_zero, Nat.mul_zero, Nat.add_zero,
        Nat.mod_eq_of_lt g.1.isLt, Nat.mod_eq_of_lt g.2.1.isLt, hg] at hgh
    have hz0 : h.2.2.val = 0 := by
      have := h.2.2.isLt; have := Nat.mod_lt (g.1.val * g.1.val + 3 * g.1.val * g.2.1.val + 2 * g.2.1.val * g.2.1.val) (by decide : 0 < 5)
      unfold heis5Q at hgh; omega
    exact hne (by
      apply Prod.ext
      · apply Fin.ext; dsimp only [heis5Group]; rw [hx0]
      · apply Prod.ext
        · apply Fin.ext; dsimp only [heis5Group]; rw [hy0]
        · apply Fin.ext; dsimp only [heis5Group]; rw [hx0, hy0, hz0])
  · have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp heis5Q_no_ap_check
      g.1.val (List.mem_range.mpr g.1.isLt)) g.2.1.val (List.mem_range.mpr g.2.1.isLt))
      h.1.val (List.mem_range.mpr h.1.isLt)) h.2.1.val (List.mem_range.mpr h.2.1.isLt)
    have hnf : (h.1.val == 0 && h.2.1.val == 0) = false := by
      cases hb : (h.1.val == 0 && h.2.1.val == 0)
      · rfl
      · simp only [Bool.and_eq_true, beq_iff_eq] at hb; exact absurd hb hxy0
    simp only [hnf, Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at hchk
    have hx2 : ((g.1.val + h.1.val) % 5 + h.1.val) % 5 = (g.1.val + 2 * h.1.val) % 5 := by
      rw [mod5_add_left]; congr 1; omega
    have hy2 : ((g.2.1.val + h.2.1.val) % 5 + h.2.1.val) % 5 = (g.2.1.val + 2 * h.2.1.val) % 5 := by
      rw [mod5_add_left]; congr 1; omega
    have hz2 : ((g.2.2.val + h.2.2.val + g.1.val * h.2.1.val) % 5 + h.2.2.val + (g.1.val + h.1.val) % 5 * h.2.1.val) % 5 =
        (g.2.2.val + 2 * h.2.2.val + 2 * g.1.val * h.2.1.val + h.1.val * h.2.1.val) % 5 := by
      have hstep : ((g.2.2.val + h.2.2.val + g.1.val * h.2.1.val) % 5 + h.2.2.val + (g.1.val + h.1.val) % 5 * h.2.1.val) % 5 =
          ((g.2.2.val + h.2.2.val + g.1.val * h.2.1.val) % 5 + h.2.2.val + ((g.1.val + h.1.val) * h.2.1.val) % 5) % 5 := by
        rw [Nat.add_mod ((g.2.2.val + h.2.2.val + g.1.val * h.2.1.val) % 5 + h.2.2.val), mod5_mul_left,
            ← Nat.add_mod ((g.2.2.val + h.2.2.val + g.1.val * h.2.1.val) % 5 + h.2.2.val) ((g.1.val + h.1.val) * h.2.1.val),
            mod5_add_right]
      rw [hstep, mod5_add_three, Nat.add_mul]; congr 1
      have h2m : 2 * g.1.val * h.2.1.val = g.1.val * h.2.1.val + g.1.val * h.2.1.val := by
        rw [Nat.two_mul, Nat.add_mul]
      omega
    rw [hx2, hy2, hz2] at hgh2
    apply hchk
    have hL : (heis5Q g.1.val g.2.1.val + heis5Q ((g.1.val + 2 * h.1.val) % 5) ((g.2.1.val + 2 * h.2.1.val) % 5)) % 5 =
        (g.2.2.val + (g.2.2.val + 2 * h.2.2.val + 2 * g.1.val * h.2.1.val + h.1.val * h.2.1.val) % 5) % 5 := by
      rw [← hg, ← hgh2]
    have hR : (2 * heis5Q ((g.1.val + h.1.val) % 5) ((g.2.1.val + h.2.1.val) % 5) + h.1.val * h.2.1.val) % 5 =
        (2 * ((g.2.2.val + h.2.2.val + g.1.val * h.2.1.val) % 5) + h.1.val * h.2.1.val) % 5 := by
      rw [← hgh]
    rw [hL, hR, mod5_add_right]
    have hR2 : (2 * ((g.2.2.val + h.2.2.val + g.1.val * h.2.1.val) % 5) + h.1.val * h.2.1.val) % 5 =
        (2 * (g.2.2.val + h.2.2.val + g.1.val * h.2.1.val) + h.1.val * h.2.1.val) % 5 := by
      rw [Nat.add_mod (2 * _), mod5_mul_right, ← Nat.add_mod]
    rw [hR2]; congr 1
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_assoc]; omega

/-! ### Part 4: Complete Pure-Kernel Classification of 6-Point Capsets in `𝔽_5^2` -/

def Is3APFreeF52 (S : Fin 5 → Fin 5 → Bool) : Prop :=
  ∀ y1 z1 y2 z2 : Fin 5, (y1 ≠ y2 ∨ z1 ≠ z2) → S y1 z1 = true → S y2 z2 = true →
    S ⟨(2 * y2.val + 5 - y1.val) % 5, Nat.mod_lt _ (by decide)⟩
      ⟨(2 * z2.val + 5 - z1.val) % 5, Nat.mod_lt _ (by decide)⟩ = false

def f52Third (i j : Nat) : Nat :=
  let yi := i / 5; let zi := i % 5
  let yj := j / 5; let zj := j % 5
  5 * ((2 * yj + 5 - yi) % 5) + ((2 * zj + 5 - zi) % 5)

def f52Mid (i j : Nat) : Nat :=
  let yi := i / 5; let zi := i % 5
  let yj := j / 5; let zj := j % 5
  5 * ((3 * (yi + yj)) % 5) + ((3 * (zi + zj)) % 5)

def f52AddForb (chosen forb v : Nat) : Nat :=
  (List.range 25).foldl (fun acc u =>
    if chosen.testBit u then acc ||| (1 <<< f52Third u v) ||| (1 <<< f52Third v u) ||| (1 <<< f52Mid u v)
    else acc) forb

def f52Seed10 : List Nat :=
  [8396899, 655459, 6307, 18874531, 12579, 10486051, 16779811, 590371, 200739, 25690147]

def f52Avail0 : List Nat := [6, 7, 8, 9, 11, 12, 13, 16, 17, 19, 21, 23, 24]

def f52Forb0 : Nat :=
  f52AddForb (1 <<< 0 ||| 1 <<< 1) (f52AddForb (1 <<< 0) 0 1) 5

/-- Pure-kernel 264-node DFS certifying simultaneously:
    (1) NO 3-AP-free extension of `{0, 1, 5}` has size `≥ 7`, and
    (2) EVERY 3-AP-free extension of `{0, 1, 5}` of size `6` belongs to `f52Seed10`! -/
def f52PinCheck : List Nat → Nat → Nat → Nat → Bool
  | [], chosen, _, sz =>
      if sz < 6 then true
      else if sz == 6 then f52Seed10.contains chosen
      else false
  | v :: vs, chosen, forb, sz =>
      if sz ≥ 7 then false
      else if sz == 6 then
        f52Seed10.contains chosen &&
        (if forb.testBit v then f52PinCheck vs chosen forb sz
         else f52PinCheck vs chosen forb sz && f52PinCheck vs (chosen ||| (1 <<< v)) (f52AddForb chosen forb v) (sz + 1))
      else if sz + 1 + vs.length < 6 then true
      else
        f52PinCheck vs chosen forb sz &&
        (if forb.testBit v then true
         else f52PinCheck vs (chosen ||| (1 <<< v)) (f52AddForb chosen forb v) (sz + 1))

theorem f52PinCheck_ok : f52PinCheck f52Avail0 35 f52Forb0 3 = true := by
  decide +kernel

def f52Reps0 : List Nat := [3238, 5234, 36624, 38216]

def f52Reps1 : List Nat :=
  [3238, 3372, 3416, 3665, 3715, 5234, 5322, 5513, 5684, 5893,
   36624, 38216, 39012, 42628, 43298, 45441, 50370, 51777, 53424, 57896,
   98482, 98602, 98633, 98885, 98964, 99462, 100881, 101396, 102476, 104453,
   106755, 110601, 114744, 115730, 122890, 165396, 165957, 168201, 172074, 180370]

def f52ApplyLin (m a b c d : Nat) : Nat :=
  (List.range 25).foldl (fun acc i =>
    if m.testBit i then
      let y := i / 5; let z := i % 5
      acc ||| (1 <<< (5 * ((a * y + b * z) % 5) + ((c * y + d * z) % 5)))
    else acc) 0

def f52Shift (m y0 z0 : Nat) : Nat :=
  (List.range 25).foldl (fun acc i =>
    if m.testBit i then
      let y := i / 5; let z := i % 5
      acc ||| (1 <<< (5 * ((y + y0) % 5) + ((z + z0) % 5)))
    else acc) 0

def f52TransInReps1 (m : Nat) : Bool :=
  (List.range 5).any fun y0 => (List.range 5).any fun z0 => f52Reps1.contains (f52Shift m y0 z0)

def f52HasEmptyCol (m : Nat) : Bool :=
  (List.range 5).any fun y => (List.range 5).all fun z => !m.testBit (5 * y + z)

def f52ApplyG0 (m v t y0 z0 : Nat) : Nat :=
  (List.range 25).foldl (fun acc i =>
    if m.testBit i then
      let y := i / 5; let z := i % 5
      acc ||| (1 <<< (5 * ((v * y + y0) % 5) + ((v * z + t * y + z0) % 5)))
    else acc) 0

def f52G0InReps0 (m : Nat) : Bool :=
  ([1, 2, 3, 4] : List Nat).any fun v =>
    (List.range 5).any fun t =>
      (List.range 5).any fun y0 =>
        (List.range 5).any fun z0 => f52Reps0.contains (f52ApplyG0 m v t y0 z0)

/-- Pure-kernel certification of:
    - all 10 `f52Seed10` masks translate into `f52Reps1`,
    - `f52Reps1` is closed under the 3 generators `E1, E2, E3` of `GL(2, 5)` modulo translation,
    - every mask in `f52Reps1` has an empty column and maps under `G0` into `f52Reps0`! -/
theorem f52_orbit_certs_ok :
    f52Seed10.all f52TransInReps1 = true ∧
    f52Reps1.all (fun m => f52TransInReps1 (f52ApplyLin m 2 0 0 1)) = true ∧
    f52Reps1.all (fun m => f52TransInReps1 (f52ApplyLin m 1 1 0 1)) = true ∧
    f52Reps1.all (fun m => f52TransInReps1 (f52ApplyLin m 0 1 1 0)) = true ∧
    f52Reps1.all f52HasEmptyCol = true ∧
    f52Reps1.all f52G0InReps0 = true := by
  decide +kernel

/-- Explicit `GL(2, 5)` word decomposition into generators `E1 = [[2,0],[0,1]]`,
    `E2 = [[1,1],[0,1]]`, `E3 = [[0,1],[1,0]]` (acts on the left: `w = [g1, g2, ...]`). -/
def matMul5 (A B : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  ((A.1 * B.1 + A.2.1 * B.2.2.1) % 5,
   (A.1 * B.2.1 + A.2.1 * B.2.2.2) % 5,
   (A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1) % 5,
   (A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2) % 5)

def gl2Gen : Nat → Nat × Nat × Nat × Nat
  | 1 => (2, 0, 0, 1)
  | 2 => (1, 1, 0, 1)
  | _ => (0, 1, 1, 0)

def evalGL2Word : List Nat → Nat × Nat × Nat × Nat
  | [] => (1, 0, 0, 1)
  | g :: gs => matMul5 (gl2Gen g) (evalGL2Word gs)

private def e1Pow : Nat → List Nat
  | 1 => []
  | 2 => [1]
  | 4 => [1, 1]
  | 3 => [1, 1, 1]
  | _ => []

private def e2Pow (k : Nat) : List Nat := List.replicate (k % 5) 2

/-- Decomposes ANY invertible `M = [[a, b], [c, d]] ∈ GL(2, 5)` as `evalGL2Word (gl2Word a b c d) = (a, b, c, d)`! -/
def gl2Word (a b c d : Nat) : List Nat :=
  let inv5 : Nat → Nat | 1 => 1 | 2 => 3 | 3 => 2 | _ => 4
  if a == 0 then
    let t := (d * inv5 b) % 5
    [3] ++ e2Pow t ++ e1Pow c ++ [3] ++ e1Pow b ++ [3]
  else
    let ca := (c * inv5 a) % 5
    let d' := (d + 5 - (ca * b) % 5) % 5
    let u := (b * inv5 d') % 5
    [3] ++ e2Pow ca ++ [3] ++ e2Pow u ++ e1Pow a ++ [3] ++ e1Pow d' ++ [3]

theorem gl2Word_ok :
    (List.range 5).all (fun a =>
      (List.range 5).all (fun b =>
        (List.range 5).all (fun c =>
          (List.range 5).all (fun d =>
            if (a * d + 4 * b * c) % 5 == 0 then true
            else evalGL2Word (gl2Word a b c d) == (a, b, c, d))))) = true := by
  decide +kernel

/-! ### Part 5: 1-Level Pure-Kernel Refutation of ALL 160 Canonical `(C_0, C_1)` Pairs -/

def heis5KillMask (x0 m0 x1 m1 : Nat) : Nat :=
  let dx := (x1 + 5 - x0) % 5
  (List.range 25).foldl (fun acc i0 =>
    if !m0.testBit i0 then acc
    else
      let y0 := i0 / 5; let z0 := i0 % 5
      (List.range 25).foldl (fun acc2 i1 =>
        if !m1.testBit i1 then acc2
        else
          let y1 := i1 / 5; let z1 := i1 % 5
          let y2 := (2 * y1 + 5 - y0) % 5
          let z2 := (2 * z1 + 5 - z0 + dx * (y1 + 5 - y0)) % 5
          acc2 ||| (1 <<< (5 * y2 + z2))) acc) 0

def heis5KillMid01 (m0 m1 : Nat) : Nat :=
  (List.range 25).foldl (fun acc i0 =>
    if !m0.testBit i0 then acc
    else
      let y0 := i0 / 5; let z0 := i0 % 5
      (List.range 25).foldl (fun acc2 i1 =>
        if !m1.testBit i1 then acc2
        else
          let y1 := i1 / 5; let z1 := i1 % 5
          let y3 := (3 * (y0 + y1)) % 5
          let z3 := (3 * (z0 + z1) + 3 * (y1 + 5 - y0)) % 5
          acc2 ||| (1 <<< (5 * y3 + z3))) acc) 0

def all25Mask : Nat := 33554431 -- `2^25 - 1`

def maskBitsList (m : Nat) : List Nat :=
  (List.range 25).filter (fun i => m.testBit i)

def checkSubsetsC2 (m0 m1 s3 s4 : Nat) : List Nat → Nat → Nat → Bool
  | [], c2, k2 =>
      if k2 < 2 || k2 > 6 then true
      else
        let f3 := heis5KillMask 2 c2 0 m0 ||| heis5KillMask 1 m1 2 c2
        let f4 := heis5KillMask 0 m0 2 c2
        let s3' := s3 &&& (all25Mask ^^^ f3)
        let s4' := s4 &&& (all25Mask ^^^ f4)
        12 + k2 + popN 25 s3' + popN 25 s4' ≤ 25
  | v :: vs, c2, k2 =>
      checkSubsetsC2 m0 m1 s3 s4 vs c2 k2 &&
      (if k2 ≥ 6 then true else checkSubsetsC2 m0 m1 s3 s4 vs (c2 ||| (1 <<< v)) (k2 + 1))

def checkHeis5Pair (m0 m1 : Nat) : Bool :=
  let s2 := all25Mask &&& (all25Mask ^^^ heis5KillMask 0 m0 1 m1)
  let s3 := all25Mask &&& (all25Mask ^^^ heis5KillMid01 m0 m1)
  let s4 := all25Mask &&& (all25Mask ^^^ heis5KillMask 1 m1 0 m0)
  if 12 + min 6 (popN 25 s2) + min 6 (popN 25 s3) + min 6 (popN 25 s4) ≤ 25 then true
  else checkSubsetsC2 m0 m1 s3 s4 (maskBitsList s2) 0 0

/-- **160-PAIR PURE-KERNEL CERTIFICATE (`140` popcount kills + `20` 1-level `C_2` kills):**
    Proves that NO `Prog3APFree` subset of `Heis_3(𝔽_5)` with `(A ∩ C_0, A ∩ C_1) ∈ f52Reps0 × f52Reps1`
    can reach size `≥ 26`! -/
theorem heis5_all_160_pairs_le_25 :
    f52Reps0.all (fun m0 => f52Reps1.all (fun m1 => checkHeis5Pair m0 m1)) = true := by
  decide +kernel

/-! ### Part 6: Soundness of `f52PinCheck` & `GL(2,5)` Orbit Closure → Master `𝔽_5^2` Capset Theorem -/

private theorem testBit_1_shl (v k : Nat) : (1 <<< v).testBit k = decide (k = v) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hkv : k = v
  · subst hkv; simp
  · by_cases hge : v ≤ k
    · have hgt : k - v = (k - v - 1) + 1 := by omega
      simp only [hge, decide_true, Bool.true_and, hkv, decide_false]
      rw [hgt, Nat.testBit_succ]; change (0 : Nat).testBit _ = false; exact Nat.zero_testBit _
    · simp [hge, hkv]

private theorem f52AddForb_sound (S : Fin 5 → Fin 5 → Bool) (hS : Is3APFreeF52 S)
    (chosen forb v : Nat) (hv : v < 25) (hcv : chosen.testBit v = false)
    (hch : ∀ i (hi : i < 25), chosen.testBit i = true → S ⟨i / 5, by omega⟩ ⟨i % 5, Nat.mod_lt _ (by decide)⟩ = true)
    (hSv : S ⟨v / 5, by omega⟩ ⟨v % 5, Nat.mod_lt _ (by decide)⟩ = true)
    (hforb : ∀ i (hi : i < 25), forb.testBit i = true → S ⟨i / 5, by omega⟩ ⟨i % 5, Nat.mod_lt _ (by decide)⟩ = false) :
    ∀ i (hi : i < 25), (f52AddForb chosen forb v).testBit i = true →
      S ⟨i / 5, by omega⟩ ⟨i % 5, Nat.mod_lt _ (by decide)⟩ = false := by
  unfold f52AddForb
  have hgen : ∀ (L : List Nat) (acc : Nat), (∀ u ∈ L, u < 25) →
      (∀ i (hi : i < 25), acc.testBit i = true → S ⟨i / 5, by omega⟩ ⟨i % 5, Nat.mod_lt _ (by decide)⟩ = false) →
      ∀ i (hi : i < 25), (L.foldl (fun a u =>
        if chosen.testBit u then a ||| (1 <<< f52Third u v) ||| (1 <<< f52Third v u) ||| (1 <<< f52Mid u v)
        else a) acc).testBit i = true →
        S ⟨i / 5, by omega⟩ ⟨i % 5, Nat.mod_lt _ (by decide)⟩ = false := by
    intro L; induction L with
    | nil => intro acc _ ha i hi h; exact ha i hi h
    | cons u us ih =>
      intro acc hL ha
      simp only [List.foldl_cons]
      apply ih _ (fun x hx => hL x (List.mem_cons_of_mem u hx))
      intro i hi hbi
      have hu25 : u < 25 := hL u (List.mem_cons_self ..)
      cases hcu : chosen.testBit u with
      | false => simp only [hcu, Bool.false_eq_true, ↓reduceIte] at hbi; exact ha i hi hbi
      | true =>
        simp only [hcu, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, testBit_1_shl, decide_eq_true_eq] at hbi
        have huv : u ≠ v := fun h => by rw [h, hcv] at hcu; exact Bool.noConfusion hcu
        have hSu := hch u hu25 hcu
        have hne_uv : (⟨u / 5, by omega⟩ : Fin 5) ≠ ⟨v / 5, by omega⟩ ∨
                      (⟨u % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ≠ ⟨v % 5, Nat.mod_lt _ (by decide)⟩ := by
          by_cases hy : u / 5 = v / 5
          · right; intro hz; have := congrArg Fin.val hz; dsimp only at this; omega
          · left; intro hy'; exact hy (congrArg Fin.val hy')
        rcases hbi with ((hacc | h1) | h2) | h3
        · exact ha i hi hacc
        · subst h1; unfold f52Third
          have hy3 : (5 * ((2 * (v / 5) + 5 - u / 5) % 5) + (2 * (v % 5) + 5 - u % 5) % 5) / 5 = (2 * (v / 5) + 5 - u / 5) % 5 := by
            have := Nat.mod_lt (2 * (v % 5) + 5 - u % 5) (by decide : 0 < 5); omega
          have hz3 : (5 * ((2 * (v / 5) + 5 - u / 5) % 5) + (2 * (v % 5) + 5 - u % 5) % 5) % 5 = (2 * (v % 5) + 5 - u % 5) % 5 := by
            have := Nat.mod_lt (2 * (v % 5) + 5 - u % 5) (by decide : 0 < 5); omega
          have hfin1 : (⟨(5 * ((2 * (v / 5) + 5 - u / 5) % 5) + (2 * (v % 5) + 5 - u % 5) % 5) / 5, by omega⟩ : Fin 5) =
              ⟨(2 * (v / 5) + 5 - u / 5) % 5, Nat.mod_lt _ (by decide)⟩ := Fin.ext hy3
          have hfin2 : (⟨(5 * ((2 * (v / 5) + 5 - u / 5) % 5) + (2 * (v % 5) + 5 - u % 5) % 5) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
              ⟨(2 * (v % 5) + 5 - u % 5) % 5, Nat.mod_lt _ (by decide)⟩ := Fin.ext hz3
          rw [hfin1, hfin2]; exact hS ⟨u / 5, by omega⟩ ⟨u % 5, Nat.mod_lt _ (by decide)⟩ ⟨v / 5, by omega⟩ ⟨v % 5, Nat.mod_lt _ (by decide)⟩ hne_uv hSu hSv
        · subst h2; unfold f52Third
          have hne_vu : (⟨v / 5, by omega⟩ : Fin 5) ≠ ⟨u / 5, by omega⟩ ∨
                        (⟨v % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ≠ ⟨u % 5, Nat.mod_lt _ (by decide)⟩ := by
            rcases hne_uv with h | h; exact Or.inl h.symm; exact Or.inr h.symm
          have hy3 : (5 * ((2 * (u / 5) + 5 - v / 5) % 5) + (2 * (u % 5) + 5 - v % 5) % 5) / 5 = (2 * (u / 5) + 5 - v / 5) % 5 := by
            have := Nat.mod_lt (2 * (u % 5) + 5 - v % 5) (by decide : 0 < 5); omega
          have hz3 : (5 * ((2 * (u / 5) + 5 - v / 5) % 5) + (2 * (u % 5) + 5 - v % 5) % 5) % 5 = (2 * (u % 5) + 5 - v % 5) % 5 := by
            have := Nat.mod_lt (2 * (u % 5) + 5 - v % 5) (by decide : 0 < 5); omega
          have hfin1 : (⟨(5 * ((2 * (u / 5) + 5 - v / 5) % 5) + (2 * (u % 5) + 5 - v % 5) % 5) / 5, by omega⟩ : Fin 5) =
              ⟨(2 * (u / 5) + 5 - v / 5) % 5, Nat.mod_lt _ (by decide)⟩ := Fin.ext hy3
          have hfin2 : (⟨(5 * ((2 * (u / 5) + 5 - v / 5) % 5) + (2 * (u % 5) + 5 - v % 5) % 5) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
              ⟨(2 * (u % 5) + 5 - v % 5) % 5, Nat.mod_lt _ (by decide)⟩ := Fin.ext hz3
          rw [hfin1, hfin2]; exact hS ⟨v / 5, by omega⟩ ⟨v % 5, Nat.mod_lt _ (by decide)⟩ ⟨u / 5, by omega⟩ ⟨u % 5, Nat.mod_lt _ (by decide)⟩ hne_vu hSv hSu
        · subst h3; unfold f52Mid
          let ym : Fin 5 := ⟨(3 * (u / 5 + v / 5)) % 5, Nat.mod_lt _ (by decide)⟩
          let zm : Fin 5 := ⟨(3 * (u % 5 + v % 5)) % 5, Nat.mod_lt _ (by decide)⟩
          have hy3 : (5 * ((3 * (u / 5 + v / 5)) % 5) + (3 * (u % 5 + v % 5)) % 5) / 5 = ym.val := by
            have := Nat.mod_lt (3 * (u % 5 + v % 5)) (by decide : 0 < 5); dsimp only [ym]; omega
          have hz3 : (5 * ((3 * (u / 5 + v / 5)) % 5) + (3 * (u % 5 + v % 5)) % 5) % 5 = zm.val := by
            have := Nat.mod_lt (3 * (u % 5 + v % 5)) (by decide : 0 < 5); dsimp only [zm]; omega
          have hfin1 : (⟨(5 * ((3 * (u / 5 + v / 5)) % 5) + (3 * (u % 5 + v % 5)) % 5) / 5, by omega⟩ : Fin 5) = ym := Fin.ext hy3
          have hfin2 : (⟨(5 * ((3 * (u / 5 + v / 5)) % 5) + (3 * (u % 5 + v % 5)) % 5) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = zm := Fin.ext hz3
          rw [hfin1, hfin2]
          cases hSm : S ym zm with
          | false => rfl
          | true =>
            exfalso
            have hne_um : (⟨u / 5, by omega⟩ : Fin 5) ≠ ym ∨ (⟨u % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) ≠ zm := by
              by_cases h1 : u / 5 = ym.val
              · right; intro hz; have h2 := congrArg Fin.val hz; dsimp only [ym, zm] at h1 h2; omega
              · left; intro hy; exact h1 (congrArg Fin.val hy)
            have hbad := hS ⟨u / 5, by omega⟩ ⟨u % 5, Nat.mod_lt _ (by decide)⟩ ym zm hne_um hSu hSm
            have hv1 : (⟨(2 * ym.val + 5 - u / 5) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨v / 5, by omega⟩ := by
              apply Fin.ext; dsimp only [ym]; omega
            have hv2 : (⟨(2 * zm.val + 5 - u % 5) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = ⟨v % 5, Nat.mod_lt _ (by decide)⟩ := by
              apply Fin.ext; dsimp only [zm]; omega
            rw [hv1, hv2, hSv] at hbad; exact Bool.noConfusion hbad
  exact hgen (List.range 25) forb (fun u hu => List.mem_range.mp hu) hforb

private theorem f52PinCheck_sound (S : Fin 5 → Fin 5 → Bool) (hS : Is3APFreeF52 S) :
    ∀ (vs : List Nat) (chosen forb sz : Nat),
      f52PinCheck vs chosen forb sz = true →
      vs.Nodup → (∀ v ∈ vs, v < 25 ∧ chosen.testBit v = false) →
      chosen < 2 ^ 25 → sz = popN 25 chosen →
      (∀ i (hi : i < 25), chosen.testBit i = true → S ⟨i / 5, by omega⟩ ⟨i % 5, Nat.mod_lt _ (by decide)⟩ = true) →
      (∀ i (hi : i < 25), forb.testBit i = true → S ⟨i / 5, by omega⟩ ⟨i % 5, Nat.mod_lt _ (by decide)⟩ = false) →
      (∀ i (hi : i < 25), S ⟨i / 5, by omega⟩ ⟨i % 5, Nat.mod_lt _ (by decide)⟩ = true → chosen.testBit i = true ∨ i ∈ vs) →
      countF52 S ≤ 6 ∧ (countF52 S = 6 → maskF52 S ∈ f52Seed10) := by
  intro vs; induction vs with
  | nil =>
    intro chosen forb sz hchk _ _ hch_lt hsz hch _ hcov
    have hmask : chosen = maskF52 S := by
      apply Nat.eq_of_testBit_eq; intro i
      by_cases hi : i < 25
      · have h5 : 5 * (i / 5) + i % 5 = i := Nat.div_add_mod i 5
        have htb := maskF52_testBit S ⟨i / 5, by omega⟩ ⟨i % 5, Nat.mod_lt _ (by decide)⟩
        dsimp only at htb; rw [h5] at htb; rw [htb]
        cases hbi : chosen.testBit i with
        | true => exact (hch i hi hbi).symm
        | false =>
          cases hSi : S ⟨i / 5, by omega⟩ ⟨i % 5, Nat.mod_lt _ (by decide)⟩ with
          | false => rfl
          | true =>
            rcases hcov i hi hSi with h1 | h2
            · rw [hbi] at h1; cases h1
            · cases h2
      · have hpow : 2 ^ 25 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hch_lt hpow),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (maskF52_lt S) hpow)]
    have hcnt : sz = countF52 S := by rw [hsz, hmask, popN_25_maskF52]
    unfold f52PinCheck at hchk
    by_cases hlt6 : sz < 6
    · exact ⟨by omega, fun h => by omega⟩
    · simp only [hlt6, ↓reduceIte] at hchk
      by_cases heq6 : sz = 6
      · simp only [beq_iff_eq, heq6, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq] at hchk
        exact ⟨by omega, fun _ => hmask ▸ hchk⟩
      · have hbf : (sz == 6) = false := beq_false_of_ne heq6
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hchk
  | cons v vs ih =>
    intro chosen forb sz hchk hnd hvs hch_lt hsz hch hforb hcov
    have hv25 : v < 25 := (hvs v (List.mem_cons_self ..)).1
    have hcv : chosen.testBit v = false := (hvs v (List.mem_cons_self ..)).2
    have hnd' := List.nodup_cons.mp hnd
    have hvs' : ∀ u ∈ vs, u < 25 ∧ chosen.testBit u = false := fun u hu => hvs u (List.mem_cons_of_mem v hu)
    -- Upper bound on `countF52 S` via `sz + 1 + vs.length`:
    have hcnt_le : countF52 S ≤ sz + 1 + vs.length := by
      rw [← popN_25_maskF52 S, hsz]
      have hsub : ∀ (M : Nat) (L : List Nat), M < 2 ^ 25 →
          (∀ i < 25, (maskF52 S).testBit i = true → M.testBit i = true ∨ i ∈ L) →
          popN 25 (maskF52 S) ≤ popN 25 M + L.length := by
        intro M L; induction L generalizing M with
        | nil =>
          intro _ hs; simp only [List.length_nil, Nat.add_zero]
          apply popN_le_of_bits; intro i hi hbi
          rcases hs i hi hbi with h | h; exact h; cases h
        | cons x xs ihL =>
          intro hM hs
          by_cases hx25 : x < 25
          · let M' := M ||| (1 <<< x)
            have hM'_lt : M' < 2 ^ 25 := Nat.or_lt_two_pow hM (by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hx25)
            have hle1 := ihL M' hM'_lt (fun i hi hbi => by
              rcases hs i hi hbi with h | h
              · left; dsimp only [M']; rw [Nat.testBit_or, h, Bool.true_or]
              · rcases List.mem_cons.mp h with rfl | hxs
                · left; dsimp only [M']; rw [Nat.testBit_or, testBit_1_shl]; simp
                · right; exact hxs)
            have hpop_step : ∀ k, popN k M' ≤ popN k M + (if x < k then 1 else 0) := by
              intro k; induction k with
              | zero => simp [popN]
              | succ k ihk =>
                simp only [popN]; dsimp only [M'] at ihk ⊢
                rw [Nat.testBit_or, testBit_1_shl]
                by_cases hxk : k = x
                · subst hxk
                  simp only [Nat.lt_irrefl, ↓reduceIte, Nat.add_zero] at ihk
                  simp only [decide_true, Bool.or_true, ↓reduceIte, Nat.lt_succ_self]
                  cases M.testBit k <;> simp <;> omega
                · have hbf : decide (k = x) = false := decide_eq_false hxk
                  rw [hbf, Bool.or_false]
                  by_cases hlt : x < k
                  · have hlt2 : x < k + 1 := by omega
                    simp only [hlt, hlt2, ↓reduceIte] at ihk ⊢; cases M.testBit k <;> simp <;> omega
                  · have hlt2 : ¬ (x < k + 1) := by omega
                    simp only [hlt, hlt2, ↓reduceIte] at ihk ⊢; cases M.testBit k <;> simp <;> omega
            have h25 := hpop_step 25
            simp only [hx25, ↓reduceIte, List.length_cons] at h25 ⊢; omega
          · have hle1 := ihL M hM (fun i hi hbi => by
              rcases hs i hi hbi with h | h
              · exact Or.inl h
              · rcases List.mem_cons.mp h with rfl | hxs; omega; exact Or.inr hxs)
            simp only [List.length_cons]; omega
      have hsub1 := hsub chosen (v :: vs) hch_lt (fun i hi hbi => by
        have h5 : 5 * (i / 5) + i % 5 = i := Nat.div_add_mod i 5
        have htb := maskF52_testBit S ⟨i / 5, by omega⟩ ⟨i % 5, Nat.mod_lt _ (by decide)⟩
        dsimp only at htb; rw [h5] at htb; rw [htb] at hbi
        exact hcov i hi hbi)
      simp only [List.length_cons] at hsub1; omega
    unfold f52PinCheck at hchk
    by_cases hge7 : sz ≥ 7
    · simp only [hge7, ↓reduceIte] at hchk; cases hchk
    · simp only [hge7, ↓reduceIte] at hchk
      by_cases heq6 : sz = 6
      · subst heq6
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
        cases hSv : S ⟨v / 5, by omega⟩ ⟨v % 5, Nat.mod_lt _ (by decide)⟩ with
        | false =>
          have hskip : f52PinCheck vs chosen forb 6 = true := by
            have h2 := hchk.2
            split at h2
            · exact h2
            · exact (Bool.and_eq_true .. |>.mp h2).1
          exact ih chosen forb 6 hskip hnd'.2 hvs' hch_lt hsz hch hforb (fun i hi hSi => by
            rcases hcov i hi hSi with h | h
            · exact Or.inl h
            · rcases List.mem_cons.mp h with rfl | hmem
              · rw [hSv] at hSi; cases hSi
              · exact Or.inr hmem)
        | true =>
          have hnf : forb.testBit v = false := by
            cases hfv : forb.testBit v
            · rfl
            · have := hforb v hv25 hfv; rw [hSv] at this; cases this
          have h2 := hchk.2; simp only [hnf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h2
          let chosen' := chosen ||| (1 <<< v)
          have hch'_lt : chosen' < 2 ^ 25 := Nat.or_lt_two_pow hch_lt (by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hv25)
          have hpop' : 6 + 1 = popN 25 chosen' := by
            rw [hsz]
            have hadd : ∀ k, popN k chosen' = popN k chosen + if v < k then 1 else 0 := by
              intro k; induction k with
              | zero => simp [popN]
              | succ k ihk =>
                simp only [popN]; dsimp only [chosen'] at ihk ⊢
                rw [Nat.testBit_or, testBit_1_shl]
                by_cases hvk : k = v
                · subst hvk
                  simp only [Nat.lt_irrefl, ↓reduceIte, Nat.add_zero] at ihk
                  simp only [decide_true, Bool.or_true, ↓reduceIte, Nat.lt_succ_self, hcv, Bool.false_eq_true]
                  omega
                · have hbf : decide (k = v) = false := decide_eq_false hvk
                  rw [hbf, Bool.or_false]
                  by_cases hlt : v < k
                  · have hlt2 : v < k + 1 := by omega
                    simp only [hlt, hlt2, ↓reduceIte] at ihk ⊢; cases chosen.testBit k <;> simp <;> omega
                  · have hlt2 : ¬ (v < k + 1) := by omega
                    simp only [hlt, hlt2, ↓reduceIte] at ihk ⊢; cases chosen.testBit k <;> simp <;> omega
            have h25 := hadd 25; simp only [hv25, ↓reduceIte] at h25; omega
          exact ih chosen' (f52AddForb chosen forb v) (6 + 1) h2.2 hnd'.2
            (fun u hu => ⟨(hvs' u hu).1, by
              dsimp only [chosen']; rw [Nat.testBit_or, (hvs' u hu).2, testBit_1_shl]
              have hne : u ≠ v := fun h => hnd'.1 (h ▸ hu)
              simp [hne]⟩)
            hch'_lt hpop'
            (fun i hi hbi => by
              dsimp only [chosen'] at hbi; rw [Nat.testBit_or, Bool.or_eq_true, testBit_1_shl, decide_eq_true_eq] at hbi
              rcases hbi with h | rfl; exact hch i hi h; exact hSv)
            (f52AddForb_sound S hS chosen forb v hv25 hcv hch hSv hforb)
            (fun i hi hSi => by
              rcases hcov i hi hSi with h | h
              · left; dsimp only [chosen']; rw [Nat.testBit_or, h, Bool.true_or]
              · rcases List.mem_cons.mp h with rfl | hmem
                · left; dsimp only [chosen']; rw [Nat.testBit_or, testBit_1_shl]; simp
                · exact Or.inr hmem)
      · have hbf : (sz == 6) = false := beq_false_of_ne heq6
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases hshort : sz + 1 + vs.length < 6
        · exact ⟨by omega, fun h => by omega⟩
        · simp only [hshort, ↓reduceIte, Bool.and_eq_true] at hchk
          cases hSv : S ⟨v / 5, by omega⟩ ⟨v % 5, Nat.mod_lt _ (by decide)⟩ with
          | false =>
            exact ih chosen forb sz hchk.1 hnd'.2 hvs' hch_lt hsz hch hforb (fun i hi hSi => by
              rcases hcov i hi hSi with h | h
              · exact Or.inl h
              · rcases List.mem_cons.mp h with rfl | hmem
                · rw [hSv] at hSi; cases hSi
                · exact Or.inr hmem)
          | true =>
            have hnf : forb.testBit v = false := by
              cases hfv : forb.testBit v
              · rfl
              · have := hforb v hv25 hfv; rw [hSv] at this; cases this
            have h2 := hchk.2; simp only [hnf, Bool.false_eq_true, ↓reduceIte] at h2
            let chosen' := chosen ||| (1 <<< v)
            have hch'_lt : chosen' < 2 ^ 25 := Nat.or_lt_two_pow hch_lt (by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hv25)
            have hpop' : sz + 1 = popN 25 chosen' := by
              rw [hsz]
              have hadd : ∀ k, popN k chosen' = popN k chosen + if v < k then 1 else 0 := by
                intro k; induction k with
                | zero => simp [popN]
                | succ k ihk =>
                  simp only [popN]; dsimp only [chosen'] at ihk ⊢
                  rw [Nat.testBit_or, testBit_1_shl]
                  by_cases hvk : k = v
                  · subst hvk
                    simp only [Nat.lt_irrefl, ↓reduceIte, Nat.add_zero] at ihk
                    simp only [decide_true, Bool.or_true, ↓reduceIte, Nat.lt_succ_self, hcv, Bool.false_eq_true]
                    omega
                  · have hbf' : decide (k = v) = false := decide_eq_false hvk
                    rw [hbf', Bool.or_false]
                    by_cases hlt : v < k
                    · have hlt2 : v < k + 1 := by omega
                      simp only [hlt, hlt2, ↓reduceIte] at ihk ⊢; cases chosen.testBit k <;> simp <;> omega
                    · have hlt2 : ¬ (v < k + 1) := by omega
                      simp only [hlt, hlt2, ↓reduceIte] at ihk ⊢; cases chosen.testBit k <;> simp <;> omega
              have h25 := hadd 25; simp only [hv25, ↓reduceIte] at h25; omega
            exact ih chosen' (f52AddForb chosen forb v) (sz + 1) h2 hnd'.2
              (fun u hu => ⟨(hvs' u hu).1, by
                dsimp only [chosen']; rw [Nat.testBit_or, (hvs' u hu).2, testBit_1_shl]
                have hne : u ≠ v := fun h => hnd'.1 (h ▸ hu)
                simp [hne]⟩)
              hch'_lt hpop'
              (fun i hi hbi => by
                dsimp only [chosen'] at hbi; rw [Nat.testBit_or, Bool.or_eq_true, testBit_1_shl, decide_eq_true_eq] at hbi
                rcases hbi with h | rfl; exact hch i hi h; exact hSv)
              (f52AddForb_sound S hS chosen forb v hv25 hcv hch hSv hforb)
              (fun i hi hSi => by
                rcases hcov i hi hSi with h | h
                · left; dsimp only [chosen']; rw [Nat.testBit_or, h, Bool.true_or]
                · rcases List.mem_cons.mp h with rfl | hmem
                  · left; dsimp only [chosen']; rw [Nat.testBit_or, testBit_1_shl]; simp
                  · exact Or.inr hmem)

private theorem f52_pinned_master (S : Fin 5 → Fin 5 → Bool) (hS : Is3APFreeF52 S)
    (h00 : S ⟨0, by decide⟩ ⟨0, by decide⟩ = true)
    (h01 : S ⟨0, by decide⟩ ⟨1, by decide⟩ = true)
    (h10 : S ⟨1, by decide⟩ ⟨0, by decide⟩ = true) :
    countF52 S ≤ 6 ∧ (countF52 S = 6 → maskF52 S ∈ f52Seed10) := by
  have hforb0 : ∀ i (hi : i < 25), f52Forb0.testBit i = true →
      S ⟨i / 5, by omega⟩ ⟨i % 5, Nat.mod_lt _ (by decide)⟩ = false := by
    unfold f52Forb0
    have h1 : ∀ i (hi : i < 25), (f52AddForb (1 <<< 0) 0 1).testBit i = true →
        S ⟨i / 5, by omega⟩ ⟨i % 5, Nat.mod_lt _ (by decide)⟩ = false :=
      f52AddForb_sound S hS (1 <<< 0) 0 1 (by decide) (by decide)
        (fun i hi hbi => by
          have : i = 0 := by rw [testBit_1_shl, decide_eq_true_eq] at hbi; exact hbi
          subst this; exact h00)
        h01 (fun _ _ h => by simp at h)
    exact f52AddForb_sound S hS (1 <<< 0 ||| 1 <<< 1) (f52AddForb (1 <<< 0) 0 1) 5 (by decide) (by decide)
      (fun i hi hbi => by
        rw [Nat.testBit_or, Bool.or_eq_true, testBit_1_shl, testBit_1_shl, decide_eq_true_eq, decide_eq_true_eq] at hbi
        rcases hbi with rfl | rfl; exact h00; exact h01)
      h10 h1
  have hcov_chk : (List.range 25).all (fun i =>
      (35 : Nat).testBit i || f52Forb0.testBit i || f52Avail0.contains i) = true := by
    decide +kernel
  have hnd_av0 : f52Avail0.Nodup := by decide +kernel
  have hvs_av0 : ∀ v ∈ f52Avail0, v < 25 ∧ (35 : Nat).testBit v = false := by
    have hchk : f52Avail0.all (fun v => v < 25 && !(35 : Nat).testBit v) = true := by decide +kernel
    intro v hv
    have h1 := List.all_eq_true.mp hchk v hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
    exact h1
  have h35_lt : (35 : Nat) < 2 ^ 25 := by decide +kernel
  have h35_pop : (3 : Nat) = popN 25 35 := by decide +kernel
  apply f52PinCheck_sound S hS f52Avail0 35 f52Forb0 3 f52PinCheck_ok
    hnd_av0 hvs_av0 h35_lt h35_pop
  · intro i hi hbi
    have hcases : i = 0 ∨ i = 1 ∨ i = 5 := by
      have hchk : (List.range 25).all (fun k => if (35 : Nat).testBit k then k == 0 || k == 1 || k == 5 else true) = true := by decide +kernel
      have h1 := List.all_eq_true.mp hchk i (List.mem_range.mpr hi)
      simp only [hbi, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with (rfl | rfl) | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases hcases with rfl | rfl | rfl
    · exact h00
    · exact h01
    · exact h10
  · exact hforb0
  · intro i hi hSi
    have h1 := List.all_eq_true.mp hcov_chk i (List.mem_range.mpr hi)
    simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h1
    rcases h1 with (h35 | hfb) | hav
    · exact Or.inl h35
    · have := hforb0 i hi hfb; rw [hSi] at this; cases this
    · exact Or.inr hav

private theorem f52_det_nonzero_of_3pts {S : Fin 5 → Fin 5 → Bool} (hS : Is3APFreeF52 S)
    {p0 p1 p2 : Fin 5 × Fin 5} (h0 : S p0.1 p0.2 = true) (h1 : S p1.1 p1.2 = true) (h2 : S p2.1 p2.2 = true)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2) :
    let u1 := (p2.1.val + 5 - p0.1.val) % 5
    let u2 := (p2.2.val + 5 - p0.2.val) % 5
    let v1 := (p1.1.val + 5 - p0.1.val) % 5
    let v2 := (p1.2.val + 5 - p0.2.val) % 5
    (u1 * v2 + 4 * v1 * u2) % 5 ≠ 0 := by
  intro u1 u2 v1 v2 hdet
  -- If `det = 0 (mod 5)` and `(v1, v2) ≠ (0, 0)`, then `(u1, u2) = λ * (v1, v2) (mod 5)` for some `λ ∈ {0, 1, 2, 3, 4}`!
  have hcol : ∃ lam : Nat, lam < 5 ∧ u1 = (lam * v1) % 5 ∧ u2 = (lam * v2) % 5 := by
    have hchk : (List.range 5).all (fun a => (List.range 5).all (fun b =>
        (List.range 5).all (fun c => (List.range 5).all (fun d =>
          if (c == 0 && d == 0) || ((a * d + 4 * c * b) % 5 != 0) then true
          else (List.range 5).any (fun l => a == (l * c) % 5 && b == (l * d) % 5))))) = true := by
      decide +kernel
    have hvnz : ¬ (v1 = 0 ∧ v2 = 0) := by
      rintro ⟨hv1, hv2⟩; apply h01
      apply Prod.ext <;> apply Fin.ext <;> dsimp only [v1, v2] at hv1 hv2 <;>
        (have := p0.1.isLt; have := p0.2.isLt; have := p1.1.isLt; have := p1.2.isLt; omega)
    have h1' := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk
      u1 (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
      u2 (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
      v1 (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
      v2 (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    have hcond : ((v1 == 0 && v2 == 0) || ((u1 * v2 + 4 * v1 * u2) % 5 != 0)) = false := by
      cases hb : ((v1 == 0 && v2 == 0) || ((u1 * v2 + 4 * v1 * u2) % 5 != 0))
      · rfl
      · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hb
        rcases hb with h | h; exact absurd h hvnz; exact absurd hdet h
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h1'
    rcases h1' with ⟨l, hl, hlu, hlv⟩; exact ⟨l, hl, hlu, hlv⟩
  rcases hcol with ⟨l, hl, hu1, hu2⟩
  have hl_cases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by omega
  rcases hl_cases with rfl | rfl | rfl | rfl | rfl
  · apply h02; apply Prod.ext <;> apply Fin.ext <;>
      (dsimp only [u1, u2] at hu1 hu2; have := p0.1.isLt; have := p0.2.isLt; have := p2.1.isLt; have := p2.2.isLt; omega)
  · apply h12; apply Prod.ext <;> apply Fin.ext <;>
      (dsimp only [u1, u2, v1, v2] at hu1 hu2; have := p0.1.isLt; have := p0.2.isLt; have := p1.1.isLt; have := p1.2.isLt; have := p2.1.isLt; have := p2.2.isLt; omega)
  · have hne : p0.1 ≠ p1.1 ∨ p0.2 ≠ p1.2 := by
      by_cases hy : p0.1 = p1.1; right; intro hz; exact h01 (Prod.ext hy hz); left; exact hy
    have hbad := hS p0.1 p0.2 p1.1 p1.2 hne h0 h1
    have hp21 : (⟨(2 * p1.1.val + 5 - p0.1.val) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = p2.1 := by
      apply Fin.ext; dsimp only; dsimp only [u1, v1] at hu1; rw [mod5_mul_right] at hu1; have := p0.1.isLt; have := p1.1.isLt; have := p2.1.isLt; omega
    have hp22 : (⟨(2 * p1.2.val + 5 - p0.2.val) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = p2.2 := by
      apply Fin.ext; dsimp only; dsimp only [u2, v2] at hu2; rw [mod5_mul_right] at hu2; have := p0.2.isLt; have := p1.2.isLt; have := p2.2.isLt; omega
    rw [hp21, hp22, h2] at hbad; exact Bool.noConfusion hbad
  · have hne : p1.1 ≠ p2.1 ∨ p1.2 ≠ p2.2 := by
      by_cases hy : p1.1 = p2.1; right; intro hz; exact h12 (Prod.ext hy hz); left; exact hy
    have hbad := hS p1.1 p1.2 p2.1 p2.2 hne h1 h2
    have hp01 : (⟨(2 * p2.1.val + 5 - p1.1.val) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = p0.1 := by
      apply Fin.ext; dsimp only; dsimp only [u1, v1] at hu1; rw [mod5_mul_right] at hu1; have := p0.1.isLt; have := p1.1.isLt; have := p2.1.isLt; omega
    have hp02 : (⟨(2 * p2.2.val + 5 - p1.2.val) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = p0.2 := by
      apply Fin.ext; dsimp only; dsimp only [u2, v2] at hu2; rw [mod5_mul_right] at hu2; have := p0.2.isLt; have := p1.2.isLt; have := p2.2.isLt; omega
    rw [hp01, hp02, h0] at hbad; exact Bool.noConfusion hbad
  · have hne : p2.1 ≠ p0.1 ∨ p2.2 ≠ p0.2 := by
      by_cases hy : p2.1 = p0.1; right; intro hz; exact h02 (Prod.ext hy.symm hz.symm); left; exact hy
    have hbad := hS p2.1 p2.2 p0.1 p0.2 hne h2 h0
    have hp11 : (⟨(2 * p0.1.val + 5 - p2.1.val) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = p1.1 := by
      apply Fin.ext; dsimp only; dsimp only [u1, v1] at hu1; rw [mod5_mul_right] at hu1; have := p0.1.isLt; have := p1.1.isLt; have := p2.1.isLt; omega
    have hp12 : (⟨(2 * p0.2.val + 5 - p2.2.val) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = p1.2 := by
      apply Fin.ext; dsimp only; dsimp only [u2, v2] at hu2; rw [mod5_mul_right] at hu2; have := p0.2.isLt; have := p1.2.isLt; have := p2.2.isLt; omega
    rw [hp11, hp12, h1] at hbad; exact Bool.noConfusion hbad

private theorem inv5_mul (x : Nat) (hx : x < 5) (hne : x ≠ 0) :
    (x * inv5 x) % 5 = 1 ∧ (inv5 x * x) % 5 = 1 := by
  have h : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> decide

private theorem gl2_inv_check :
    (List.range 5).all (fun a => (List.range 5).all (fun b =>
      (List.range 5).all (fun c => (List.range 5).all (fun d =>
        let dt := (a * d + 4 * b * c) % 5
        if dt == 0 then true
        else
          let di := inv5 dt
          (List.range 5).all (fun x => (List.range 5).all (fun y =>
            let rx := (a * x + b * y) % 5
            let ry := (c * x + d * y) % 5
            ((di * (d * rx + (5 - b) * ry)) % 5 == x) &&
            ((di * ((5 - c) * rx + a * ry)) % 5 == y) &&
            ((a * ((di * (d * x + (5 - b) * y)) % 5) + b * ((di * ((5 - c) * x + a * y)) % 5)) % 5 == x) &&
            ((c * ((di * (d * x + (5 - b) * y)) % 5) + d * ((di * ((5 - c) * x + a * y)) % 5)) % 5 == y))))))) = true := by
  decide +kernel

private theorem affine_3ap_mod5 (a b c x1 x2 w1 w2 : Nat) (hx1 : x1 < 5) (_hx2 : x2 < 5) (hw1 : w1 < 5) (_hw2 : w2 < 5) :
    (a + b * ((2 * x2 + 5 - x1) % 5) + c * ((2 * w2 + 5 - w1) % 5)) % 5 =
    (2 * ((a + b * x2 + c * w2) % 5) + 5 - (a + b * x1 + c * w1) % 5) % 5 := by
  have hL : (a + b * ((2 * x2 + 5 - x1) % 5) + c * ((2 * w2 + 5 - w1) % 5)) % 5 =
      (a + b * (2 * x2 + 5 - x1) + c * (2 * w2 + 5 - w1)) % 5 := by
    have hb1 : (b * ((2 * x2 + 5 - x1) % 5)) % 5 = (b * (2 * x2 + 5 - x1)) % 5 := mod5_mul_right _ _
    have hc1 : (c * ((2 * w2 + 5 - w1) % 5)) % 5 = (c * (2 * w2 + 5 - w1)) % 5 := mod5_mul_right _ _
    rw [Nat.add_mod (a + b * ((2 * x2 + 5 - x1) % 5)), hc1,
        Nat.add_mod a (b * ((2 * x2 + 5 - x1) % 5)), hb1,
        ← Nat.add_mod a (b * (2 * x2 + 5 - x1)), ← Nat.add_mod (a + b * (2 * x2 + 5 - x1))]
  rw [hL]
  have hsum : (a + b * (2 * x2 + 5 - x1) + c * (2 * w2 + 5 - w1)) + (a + b * x1 + c * w1) =
      2 * (a + b * x2 + c * w2) + 5 * (b + c) := by
    have hbx : b * (2 * x2 + 5 - x1) + b * x1 = b * (2 * x2 + 5) := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have hcw : c * (2 * w2 + 5 - w1) + c * w1 = c * (2 * w2 + 5) := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have hbx2 : b * (2 * x2 + 5) = 2 * (b * x2) + 5 * b := by rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm b 5]
    have hcw2 : c * (2 * w2 + 5) = 2 * (c * w2) + 5 * c := by rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm c 5]
    rw [hbx2] at hbx; rw [hcw2] at hcw
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; omega
  have hR1 : ((2 * ((a + b * x2 + c * w2) % 5) + 5 - (a + b * x1 + c * w1) % 5) + (a + b * x1 + c * w1) % 5) % 5 =
      (2 * (a + b * x2 + c * w2)) % 5 := by
    have hlt := Nat.mod_lt (a + b * x1 + c * w1) (by decide : 0 < 5)
    rw [Nat.sub_add_cancel (by omega), Nat.add_mod_right, mod5_mul_right]
  have hL1 : ((a + b * (2 * x2 + 5 - x1) + c * (2 * w2 + 5 - w1)) + (a + b * x1 + c * w1)) % 5 =
      (2 * (a + b * x2 + c * w2)) % 5 := by
    rw [hsum, Nat.mul_comm 5, Nat.add_mul_mod_self_right]
  have h1_ := Nat.mod_lt (a + b * (2 * x2 + 5 - x1) + c * (2 * w2 + 5 - w1)) (by decide : 0 < 5)
  have h2_ := Nat.mod_lt (2 * ((a + b * x2 + c * w2) % 5) + 5 - (a + b * x1 + c * w1) % 5) (by decide : 0 < 5)
  have h3_ := Nat.mod_lt (a + b * x1 + c * w1) (by decide : 0 < 5)
  have hL2 : ((a + b * (2 * x2 + 5 - x1) + c * (2 * w2 + 5 - w1)) % 5 + (a + b * x1 + c * w1) % 5) % 5 =
      ((2 * ((a + b * x2 + c * w2) % 5) + 5 - (a + b * x1 + c * w1) % 5) % 5 + (a + b * x1 + c * w1) % 5) % 5 := by
    rw [← Nat.add_mod, hL1, ← hR1, Nat.add_mod (_ + 5 - _), Nat.mod_mod]
  omega

private theorem f52_exists_3pts {S : Fin 5 → Fin 5 → Bool} (hge3 : 3 ≤ countF52 S) :
    ∃ p0 p1 p2 : Fin 5 × Fin 5,
      S p0.1 p0.2 = true ∧ S p1.1 p1.2 = true ∧ S p2.1 p2.2 = true ∧
      p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 := by
  let L := ((List.finRange 5).flatMap fun y => (List.finRange 5).map fun z => (y, z)).filter (fun p => S p.1 p.2)
  have hlen : L.length = countF52 S := by
    unfold L countF52
    have haux : ∀ (Ly : List (Fin 5)),
        ((Ly.flatMap fun y => (List.finRange 5).map fun z => (y, z)).filter (fun p => S p.1 p.2)).length =
        (Ly.map fun y => ((List.finRange 5).map fun z => if S y z then 1 else 0).sum).sum := by
      intro Ly; induction Ly with
      | nil => rfl
      | cons y ys ih =>
        simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons, List.sum_cons, ih]
        congr 1
        have hrow : ∀ (Lz : List (Fin 5)),
            ((Lz.map fun z => (y, z)).filter (fun p => S p.1 p.2)).length =
            (Lz.map fun z => if S y z then 1 else 0).sum := by
          intro Lz; induction Lz with
          | nil => rfl
          | cons z zs ihz =>
            simp only [List.map_cons, List.filter_cons, List.sum_cons]
            cases S y z <;> simp [ihz] <;> omega
        exact hrow (List.finRange 5)
    exact haux (List.finRange 5)
  have hnd : L.Nodup := by
    have hnd_all : ((List.finRange 5).flatMap fun y => (List.finRange 5).map fun z => (y, z)).Nodup := by decide
    exact hnd_all.filter _
  cases hL : L with
  | nil => rw [hL] at hlen; simp at hlen; omega
  | cons p0 r0 =>
    cases r0 with
    | nil => rw [hL] at hlen; simp at hlen; omega
    | cons p1 r1 =>
      cases r1 with
      | nil => rw [hL] at hlen; simp at hlen; omega
      | cons p2 r2 =>
        rw [hL] at hnd
        have hnd0 := List.nodup_cons.mp hnd
        have hnd1 := List.nodup_cons.mp hnd0.2
        have hm0 : p0 ∈ L := hL ▸ List.mem_cons_self ..
        have hm1 : p1 ∈ L := hL ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)
        have hm2 : p2 ∈ L := hL ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        exact ⟨p0, p1, p2, (List.mem_filter.mp hm0).2, (List.mem_filter.mp hm1).2, (List.mem_filter.mp hm2).2,
          fun h => hnd0.1 (h ▸ List.mem_cons_self ..),
          fun h => hnd0.1 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)),
          fun h => hnd1.1 (h ▸ List.mem_cons_self ..)⟩

private theorem f52ApplyLin_lt (m a b c d : Nat) : f52ApplyLin m a b c d < 2 ^ 25 := by
  unfold f52ApplyLin
  have hgen : ∀ (L : List Nat) (acc : Nat), acc < 2 ^ 25 →
      (L.foldl (fun acc i =>
        if m.testBit i then
          let y := i / 5; let z := i % 5
          acc ||| (1 <<< (5 * ((a * y + b * z) % 5) + ((c * y + d * z) % 5)))
        else acc) acc) < 2 ^ 25 := by
    intro L; induction L with
    | nil => intro acc h; exact h
    | cons x xs ih =>
      intro acc hacc; simp only [List.foldl_cons]; apply ih
      split
      · apply Nat.or_lt_two_pow hacc
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.pow_lt_pow_right (by decide) (by
          have := Nat.mod_lt (a * (x / 5) + b * (x % 5)) (by decide : 0 < 5)
          have := Nat.mod_lt (c * (x / 5) + d * (x % 5)) (by decide : 0 < 5); omega)
      · exact hacc
  exact hgen (List.range 25) 0 (by decide)

private theorem f52Shift_lt (m y0 z0 : Nat) : f52Shift m y0 z0 < 2 ^ 25 := by
  unfold f52Shift
  have hgen : ∀ (L : List Nat) (acc : Nat), acc < 2 ^ 25 →
      (L.foldl (fun acc i =>
        if m.testBit i then
          let y := i / 5; let z := i % 5
          acc ||| (1 <<< (5 * ((y + y0) % 5) + ((z + z0) % 5)))
        else acc) acc) < 2 ^ 25 := by
    intro L; induction L with
    | nil => intro acc h; exact h
    | cons x xs ih =>
      intro acc hacc; simp only [List.foldl_cons]; apply ih
      split
      · apply Nat.or_lt_two_pow hacc
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.pow_lt_pow_right (by decide) (by
          have := Nat.mod_lt (x / 5 + y0) (by decide : 0 < 5)
          have := Nat.mod_lt (x % 5 + z0) (by decide : 0 < 5); omega)
      · exact hacc
  exact hgen (List.range 25) 0 (by decide)

private theorem f52ApplyLin_testBit (m a b c d : Nat) (_hm : m < 2 ^ 25) (k : Nat) (_hk : k < 25) :
    (f52ApplyLin m a b c d).testBit k = true ↔
    ∃ i < 25, m.testBit i = true ∧ 5 * ((a * (i / 5) + b * (i % 5)) % 5) + (c * (i / 5) + d * (i % 5)) % 5 = k := by
  unfold f52ApplyLin
  have hgen : ∀ (L : List Nat) (acc : Nat),
      ((L.foldl (fun acc i =>
        if m.testBit i then
          let y := i / 5; let z := i % 5
          acc ||| (1 <<< (5 * ((a * y + b * z) % 5) + ((c * y + d * z) % 5)))
        else acc) acc).testBit k = true ↔
      acc.testBit k = true ∨ ∃ i ∈ L, m.testBit i = true ∧
        5 * ((a * (i / 5) + b * (i % 5)) % 5) + (c * (i / 5) + d * (i % 5)) % 5 = k) := by
    intro L; induction L with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc; simp only [List.foldl_cons, ih]; constructor
      · rintro (hacc | ⟨i, hi, hmi, heq⟩)
        · cases hmx : m.testBit x with
          | false => simp only [hmx, Bool.false_eq_true, ↓reduceIte] at hacc; exact Or.inl hacc
          | true =>
            simp only [hmx, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, testBit_1_shl, decide_eq_true_eq] at hacc
            rcases hacc with h1 | h2
            · exact Or.inl h1
            · exact Or.inr ⟨x, List.mem_cons_self .., hmx, h2.symm⟩
        · exact Or.inr ⟨i, List.mem_cons_of_mem x hi, hmi, heq⟩
      · rintro (hacc | ⟨i, hi, hmi, heq⟩)
        · left; cases hmx : m.testBit x <;> simp [Nat.testBit_or, hacc]
        · rcases List.mem_cons.mp hi with rfl | hxs
          · left; simp only [hmi, ↓reduceIte, Nat.testBit_or, testBit_1_shl, heq, decide_true, Bool.or_true]
          · exact Or.inr ⟨i, hxs, hmi, heq⟩
  have h := hgen (List.range 25) 0
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range] at h
  exact h

private theorem f52Shift_testBit (m y0 z0 : Nat) (k : Nat) :
    (f52Shift m y0 z0).testBit k = true ↔
    ∃ i < 25, m.testBit i = true ∧ 5 * ((i / 5 + y0) % 5) + (i % 5 + z0) % 5 = k := by
  unfold f52Shift
  have hgen : ∀ (L : List Nat) (acc : Nat),
      ((L.foldl (fun acc i =>
        if m.testBit i then
          let y := i / 5; let z := i % 5
          acc ||| (1 <<< (5 * ((y + y0) % 5) + ((z + z0) % 5)))
        else acc) acc).testBit k = true ↔
      acc.testBit k = true ∨ ∃ i ∈ L, m.testBit i = true ∧
        5 * ((i / 5 + y0) % 5) + (i % 5 + z0) % 5 = k) := by
    intro L; induction L with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc; simp only [List.foldl_cons, ih]; constructor
      · rintro (hacc | ⟨i, hi, hmi, heq⟩)
        · cases hmx : m.testBit x with
          | false => simp only [hmx, Bool.false_eq_true, ↓reduceIte] at hacc; exact Or.inl hacc
          | true =>
            simp only [hmx, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, testBit_1_shl, decide_eq_true_eq] at hacc
            rcases hacc with h1 | h2
            · exact Or.inl h1
            · exact Or.inr ⟨x, List.mem_cons_self .., hmx, h2.symm⟩
        · exact Or.inr ⟨i, List.mem_cons_of_mem x hi, hmi, heq⟩
      · rintro (hacc | ⟨i, hi, hmi, heq⟩)
        · left; cases hmx : m.testBit x <;> simp [Nat.testBit_or, hacc]
        · rcases List.mem_cons.mp hi with rfl | hxs
          · left; simp only [hmi, ↓reduceIte, Nat.testBit_or, testBit_1_shl, heq, decide_true, Bool.or_true]
          · exact Or.inr ⟨i, hxs, hmi, heq⟩
  have h := hgen (List.range 25) 0
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range] at h
  exact h

private theorem f52Shift_comp (m y1 z1 y2 z2 : Nat) (_hm : m < 2 ^ 25) :
    f52Shift (f52Shift m y1 z1) y2 z2 = f52Shift m ((y1 + y2) % 5) ((z1 + z2) % 5) := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 25
  · apply Bool.eq_iff_iff.mpr; rw [f52Shift_testBit, f52Shift_testBit]; constructor
    · rintro ⟨j, hj, hmj, heq⟩
      rw [f52Shift_testBit] at hmj
      rcases hmj with ⟨i, hi, hmi, hjeq⟩
      refine ⟨i, hi, hmi, ?_⟩
      have hjy : j / 5 = (i / 5 + y1) % 5 := by have := Nat.mod_lt (i % 5 + z1) (by decide : 0 < 5); omega
      have hjz : j % 5 = (i % 5 + z1) % 5 := by have := Nat.mod_lt (i % 5 + z1) (by decide : 0 < 5); omega
      rw [hjy, hjz] at heq
      rw [mod5_add_left, mod5_add_left, Nat.add_assoc, Nat.add_assoc] at heq
      rw [mod5_add_right, mod5_add_right]; exact heq
    · rintro ⟨i, hi, hmi, heq⟩
      let j := 5 * ((i / 5 + y1) % 5) + (i % 5 + z1) % 5
      have hj : j < 25 := by
        have := Nat.mod_lt (i / 5 + y1) (by decide : 0 < 5)
        have := Nat.mod_lt (i % 5 + z1) (by decide : 0 < 5); omega
      refine ⟨j, hj, (f52Shift_testBit m y1 z1 j).mpr ⟨i, hi, hmi, rfl⟩, ?_⟩
      have hjy : j / 5 = (i / 5 + y1) % 5 := by dsimp only [j]; have := Nat.mod_lt (i % 5 + z1) (by decide : 0 < 5); omega
      have hjz : j % 5 = (i % 5 + z1) % 5 := by dsimp only [j]; have := Nat.mod_lt (i % 5 + z1) (by decide : 0 < 5); omega
      rw [hjy, hjz, mod5_add_left, mod5_add_left, Nat.add_assoc, Nat.add_assoc]
      rw [mod5_add_right, mod5_add_right] at heq; exact heq
  · have hpow : 2 ^ 25 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (f52Shift_lt _ _ _) hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (f52Shift_lt _ _ _) hpow)]

private theorem f52ApplyLin_shift (m a b c d y0 z0 : Nat) (hm : m < 2 ^ 25) :
    f52ApplyLin (f52Shift m y0 z0) a b c d =
    f52Shift (f52ApplyLin m a b c d) ((a * y0 + b * z0) % 5) ((c * y0 + d * z0) % 5) := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 25
  · apply Bool.eq_iff_iff.mpr
    rw [f52ApplyLin_testBit _ _ _ _ _ (f52Shift_lt m y0 z0) k hk, f52Shift_testBit]
    constructor
    · rintro ⟨j, hj, hmj, heq⟩
      rw [f52Shift_testBit] at hmj; rcases hmj with ⟨i, hi, hmi, hjeq⟩
      let r := 5 * ((a * (i / 5) + b * (i % 5)) % 5) + (c * (i / 5) + d * (i % 5)) % 5
      have hr : r < 25 := by
        have := Nat.mod_lt (a * (i / 5) + b * (i % 5)) (by decide : 0 < 5)
        have := Nat.mod_lt (c * (i / 5) + d * (i % 5)) (by decide : 0 < 5); omega
      refine ⟨r, hr, (f52ApplyLin_testBit m a b c d hm r hr).mpr ⟨i, hi, hmi, rfl⟩, ?_⟩
      have hjy : j / 5 = (i / 5 + y0) % 5 := by have := Nat.mod_lt (i % 5 + z0) (by decide : 0 < 5); omega
      have hjz : j % 5 = (i % 5 + z0) % 5 := by have := Nat.mod_lt (i % 5 + z0) (by decide : 0 < 5); omega
      have hry : r / 5 = (a * (i / 5) + b * (i % 5)) % 5 := by dsimp only [r]; have := Nat.mod_lt (c * (i / 5) + d * (i % 5)) (by decide : 0 < 5); omega
      have hrz : r % 5 = (c * (i / 5) + d * (i % 5)) % 5 := by dsimp only [r]; have := Nat.mod_lt (c * (i / 5) + d * (i % 5)) (by decide : 0 < 5); omega
      rw [hjy, hjz] at heq; rw [hry, hrz]
      have hm1 : (a * ((i / 5 + y0) % 5) + b * ((i % 5 + z0) % 5)) % 5 =
          ((a * (i / 5) + b * (i % 5)) % 5 + (a * y0 + b * z0) % 5) % 5 := by
        rw [Nat.add_mod (a * _), mod5_mul_right, mod5_mul_right, ← Nat.add_mod, Nat.mul_add, Nat.mul_add]
        rw [Nat.add_mod (_ % 5), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; ac_rfl
      have hm2 : (c * ((i / 5 + y0) % 5) + d * ((i % 5 + z0) % 5)) % 5 =
          ((c * (i / 5) + d * (i % 5)) % 5 + (c * y0 + d * z0) % 5) % 5 := by
        rw [Nat.add_mod (c * _), mod5_mul_right, mod5_mul_right, ← Nat.add_mod, Nat.mul_add, Nat.mul_add]
        rw [Nat.add_mod (_ % 5), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; ac_rfl
      rw [← hm1, ← hm2]; exact heq
    · rintro ⟨r, hr, hmr, heq⟩
      rw [f52ApplyLin_testBit m a b c d hm r hr] at hmr; rcases hmr with ⟨i, hi, hmi, hreq⟩
      let j := 5 * ((i / 5 + y0) % 5) + (i % 5 + z0) % 5
      have hj : j < 25 := by
        have := Nat.mod_lt (i / 5 + y0) (by decide : 0 < 5)
        have := Nat.mod_lt (i % 5 + z0) (by decide : 0 < 5); omega
      refine ⟨j, hj, (f52Shift_testBit m y0 z0 j).mpr ⟨i, hi, hmi, rfl⟩, ?_⟩
      have hjy : j / 5 = (i / 5 + y0) % 5 := by dsimp only [j]; have := Nat.mod_lt (i % 5 + z0) (by decide : 0 < 5); omega
      have hjz : j % 5 = (i % 5 + z0) % 5 := by dsimp only [j]; have := Nat.mod_lt (i % 5 + z0) (by decide : 0 < 5); omega
      have hry : r / 5 = (a * (i / 5) + b * (i % 5)) % 5 := by have := Nat.mod_lt (c * (i / 5) + d * (i % 5)) (by decide : 0 < 5); omega
      have hrz : r % 5 = (c * (i / 5) + d * (i % 5)) % 5 := by have := Nat.mod_lt (c * (i / 5) + d * (i % 5)) (by decide : 0 < 5); omega
      rw [hry, hrz] at heq; rw [hjy, hjz]
      have hm1 : (a * ((i / 5 + y0) % 5) + b * ((i % 5 + z0) % 5)) % 5 =
          ((a * (i / 5) + b * (i % 5)) % 5 + (a * y0 + b * z0) % 5) % 5 := by
        rw [Nat.add_mod (a * _), mod5_mul_right, mod5_mul_right, ← Nat.add_mod, Nat.mul_add, Nat.mul_add]
        rw [Nat.add_mod (_ % 5), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; ac_rfl
      have hm2 : (c * ((i / 5 + y0) % 5) + d * ((i % 5 + z0) % 5)) % 5 =
          ((c * (i / 5) + d * (i % 5)) % 5 + (c * y0 + d * z0) % 5) % 5 := by
        rw [Nat.add_mod (c * _), mod5_mul_right, mod5_mul_right, ← Nat.add_mod, Nat.mul_add, Nat.mul_add]
        rw [Nat.add_mod (_ % 5), Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; ac_rfl
      rw [hm1, hm2]; exact heq
  · have hpow : 2 ^ 25 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (f52ApplyLin_lt _ _ _ _ _) hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (f52Shift_lt _ _ _) hpow)]

private theorem f52ApplyLin_comp (m : Nat) (A B : Nat × Nat × Nat × Nat) (hm : m < 2 ^ 25) :
    f52ApplyLin (f52ApplyLin m B.1 B.2.1 B.2.2.1 B.2.2.2) A.1 A.2.1 A.2.2.1 A.2.2.2 =
    f52ApplyLin m (matMul5 A B).1 (matMul5 A B).2.1 (matMul5 A B).2.2.1 (matMul5 A B).2.2.2 := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 25
  · apply Bool.eq_iff_iff.mpr
    rw [f52ApplyLin_testBit _ _ _ _ _ (f52ApplyLin_lt ..) k hk, f52ApplyLin_testBit _ _ _ _ _ hm k hk]
    have hmul_id : ∀ (a1 a2 b1 b2 b3 b4 y z : Nat),
        (a1 * ((b1 * y + b2 * z) % 5) + a2 * ((b3 * y + b4 * z) % 5)) % 5 =
        (((a1 * b1 + a2 * b3) % 5) * y + ((a1 * b2 + a2 * b4) % 5) * z) % 5 := by
      intro a1 a2 b1 b2 b3 b4 y z
      rw [Nat.add_mod (a1 * _), mod5_mul_right, mod5_mul_right, ← Nat.add_mod, Nat.mul_add, Nat.mul_add]
      rw [Nat.add_mod (((a1 * b1 + a2 * b3) % 5) * y), mod5_mul_left, mod5_mul_left, ← Nat.add_mod, Nat.add_mul, Nat.add_mul]
      congr 1; ac_rfl
    constructor
    · rintro ⟨j, hj, hmj, heq⟩
      rw [f52ApplyLin_testBit _ _ _ _ _ hm j hj] at hmj; rcases hmj with ⟨i, hi, hmi, hjeq⟩
      refine ⟨i, hi, hmi, ?_⟩
      have hjy : j / 5 = (B.1 * (i / 5) + B.2.1 * (i % 5)) % 5 := by
        have := Nat.mod_lt (B.2.2.1 * (i / 5) + B.2.2.2 * (i % 5)) (by decide : 0 < 5); omega
      have hjz : j % 5 = (B.2.2.1 * (i / 5) + B.2.2.2 * (i % 5)) % 5 := by
        have := Nat.mod_lt (B.2.2.1 * (i / 5) + B.2.2.2 * (i % 5)) (by decide : 0 < 5); omega
      rw [hjy, hjz, hmul_id, hmul_id] at heq; exact heq
    · rintro ⟨i, hi, hmi, heq⟩
      let j := 5 * ((B.1 * (i / 5) + B.2.1 * (i % 5)) % 5) + (B.2.2.1 * (i / 5) + B.2.2.2 * (i % 5)) % 5
      have hj : j < 25 := by
        have := Nat.mod_lt (B.1 * (i / 5) + B.2.1 * (i % 5)) (by decide : 0 < 5)
        have := Nat.mod_lt (B.2.2.1 * (i / 5) + B.2.2.2 * (i % 5)) (by decide : 0 < 5); omega
      refine ⟨j, hj, (f52ApplyLin_testBit _ _ _ _ _ hm j hj).mpr ⟨i, hi, hmi, rfl⟩, ?_⟩
      have hjy : j / 5 = (B.1 * (i / 5) + B.2.1 * (i % 5)) % 5 := by
        dsimp only [j]; have := Nat.mod_lt (B.2.2.1 * (i / 5) + B.2.2.2 * (i % 5)) (by decide : 0 < 5); omega
      have hjz : j % 5 = (B.2.2.1 * (i / 5) + B.2.2.2 * (i % 5)) % 5 := by
        dsimp only [j]; have := Nat.mod_lt (B.2.2.1 * (i / 5) + B.2.2.2 * (i % 5)) (by decide : 0 < 5); omega
      rw [hjy, hjz, hmul_id, hmul_id]; exact heq
  · have hpow : 2 ^ 25 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (f52ApplyLin_lt _ _ _ _ _) hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (f52ApplyLin_lt _ _ _ _ _) hpow)]

private theorem f52ApplyLin_id (m : Nat) (hm : m < 2 ^ 25) :
    f52ApplyLin m 1 0 0 1 = m := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 25
  · apply Bool.eq_iff_iff.mpr; rw [f52ApplyLin_testBit m 1 0 0 1 hm k hk]; constructor
    · rintro ⟨i, hi, hmi, heq⟩
      have : i = k := by
        simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at heq
        have hy : i / 5 < 5 := by omega
        have hz : i % 5 < 5 := Nat.mod_lt _ (by decide)
        rw [Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hz] at heq; omega
      exact this ▸ hmi
    · intro hmk; refine ⟨k, hk, hmk, ?_⟩
      simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.zero_add]
      have hy : k / 5 < 5 := by omega
      have hz : k % 5 < 5 := Nat.mod_lt _ (by decide)
      rw [Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hz]; omega
  · have hpow : 2 ^ 25 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (f52ApplyLin_lt ..) hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm hpow)]

private theorem f52_transInReps1_of_gen {m g : Nat} (hm : m < 2 ^ 25)
    (h1 : f52TransInReps1 m = true) :
    let G := gl2Gen g
    f52TransInReps1 (f52ApplyLin m G.1 G.2.1 G.2.2.1 G.2.2.2) = true := by
  unfold f52TransInReps1 at h1 ⊢
  simp only [List.any_eq_true, List.mem_range, List.contains_eq_mem, decide_eq_true_eq] at h1 ⊢
  rcases h1 with ⟨y0, hy0, z0, hz0, hmem⟩
  let r := f52Shift m y0 z0
  have hgen_closed : f52TransInReps1 (f52ApplyLin r (gl2Gen g).1 (gl2Gen g).2.1 (gl2Gen g).2.2.1 (gl2Gen g).2.2.2) = true := by
    rcases f52_orbit_certs_ok with ⟨_, hE1, hE2, hE3, _, _⟩
    match g with
    | 1 => exact List.all_eq_true.mp hE1 r hmem
    | 2 => exact List.all_eq_true.mp hE2 r hmem
    | 0 => exact List.all_eq_true.mp hE3 r hmem
    | _ + 3 => exact List.all_eq_true.mp hE3 r hmem
  unfold f52TransInReps1 at hgen_closed
  simp only [List.any_eq_true, List.mem_range, List.contains_eq_mem, decide_eq_true_eq] at hgen_closed
  rcases hgen_closed with ⟨y1, hy1, z1, hz1, hmem2⟩
  dsimp only [r] at hmem2
  rw [f52ApplyLin_shift m _ _ _ _ y0 z0 hm, f52Shift_comp _ _ _ _ _ (f52ApplyLin_lt ..)] at hmem2
  exact ⟨_, Nat.mod_lt _ (by decide), _, Nat.mod_lt _ (by decide), hmem2⟩

/-- **MASTER `𝔽_5^2` CAPSET CLASSIFICATION THEOREM:**
    For EVERY 3-AP-free subset `S ⊆ 𝔽_5^2`:
    1. `|S| ≤ 6`;
    2. If `|S| = 6`, then:
       - `S` translates into `f52Reps1` (40 masks),
       - `S` has an empty column `∃ y0 : Fin 5, ∀ z : Fin 5, S y0 z = false`, and
       - `S` maps under the `Heis_3(𝔽_5)` coset-stabilizer `G0` into `f52Reps0` (4 masks)! -/
theorem f52_capset_master (S : Fin 5 → Fin 5 → Bool) (hS : Is3APFreeF52 S) :
    countF52 S ≤ 6 ∧
    (countF52 S = 6 →
      f52TransInReps1 (maskF52 S) = true ∧
      (∃ y0 : Fin 5, ∀ z : Fin 5, S y0 z = false) ∧
      f52G0InReps0 (maskF52 S) = true) := by
  by_cases hlt3 : countF52 S < 3
  · exact ⟨by omega, fun h => by omega⟩
  · obtain ⟨p0, p1, p2, h0, h1, h2, h01, h02, h12⟩ := f52_exists_3pts (S := S) (by omega)
    let u1 := (p2.1.val + 5 - p0.1.val) % 5
    let u2 := (p2.2.val + 5 - p0.2.val) % 5
    let v1 := (p1.1.val + 5 - p0.1.val) % 5
    let v2 := (p1.2.val + 5 - p0.2.val) % 5
    have hdet : (u1 * v2 + 4 * v1 * u2) % 5 ≠ 0 := f52_det_nonzero_of_3pts hS h0 h1 h2 h01 h02 h12
    let det := (u1 * v2 + 4 * v1 * u2) % 5
    have hdet_lt : det < 5 := Nat.mod_lt _ (by decide)
    let deti := inv5 det
    have hdet_inv : (det * deti) % 5 = 1 ∧ (deti * det) % 5 = 1 := inv5_mul det hdet_lt hdet
    -- Affine bijection `φ(y, z) = p0 + y*(u1, u2) + z*(v1, v2)`
    let φ : Fin 5 × Fin 5 → Fin 5 × Fin 5 := fun q =>
      (⟨(p0.1.val + u1 * q.1.val + v1 * q.2.val) % 5, Nat.mod_lt _ (by decide)⟩,
       ⟨(p0.2.val + u2 * q.1.val + v2 * q.2.val) % 5, Nat.mod_lt _ (by decide)⟩)
    let ψ : Fin 5 × Fin 5 → Fin 5 × Fin 5 := fun q =>
      let dy := (q.1.val + 5 - p0.1.val) % 5
      let dz := (q.2.val + 5 - p0.2.val) % 5
      (⟨(deti * (v2 * dy + (5 - v1) * dz)) % 5, Nat.mod_lt _ (by decide)⟩,
       ⟨(deti * ((5 - u2) * dy + u1 * dz)) % 5, Nat.mod_lt _ (by decide)⟩)
    have hinv_lin : ∀ x y : Nat, x < 5 → y < 5 →
        (deti * (v2 * ((u1 * x + v1 * y) % 5) + (5 - v1) * ((u2 * x + v2 * y) % 5))) % 5 = x ∧
        (deti * ((5 - u2) * ((u1 * x + v1 * y) % 5) + u1 * ((u2 * x + v2 * y) % 5))) % 5 = y ∧
        (u1 * ((deti * (v2 * x + (5 - v1) * y)) % 5) + v1 * ((deti * ((5 - u2) * x + u1 * y)) % 5)) % 5 = x ∧
        (u2 * ((deti * (v2 * x + (5 - v1) * y)) % 5) + v2 * ((deti * ((5 - u2) * x + u1 * y)) % 5)) % 5 = y := by
      intro x y hx hy
      have h1' := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp gl2_inv_check
        u1 (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
        v1 (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
        u2 (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
        v2 (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
      have hdt_eq : (u1 * v2 + 4 * v1 * u2) % 5 = det := rfl
      have hbf : ((u1 * v2 + 4 * v1 * u2) % 5 == 0) = false := beq_false_of_ne hdet
      dsimp only at h1'
      rw [hbf] at h1'; simp only [Bool.false_eq_true, ↓reduceIte] at h1'
      have h2' := List.all_eq_true.mp (List.all_eq_true.mp h1' x (List.mem_range.mpr hx)) y (List.mem_range.mpr hy)
      simp only [Bool.and_eq_true, beq_iff_eq] at h2'
      exact ⟨h2'.1.1.1, h2'.1.1.2, h2'.1.2, h2'.2⟩
    have hinv1 : ∀ q, ψ (φ q) = q := by
      intro q; apply Prod.ext <;> apply Fin.ext <;> dsimp only [φ, ψ]
      · have hdy : ((p0.1.val + u1 * q.1.val + v1 * q.2.val) % 5 + 5 - p0.1.val) % 5 = (u1 * q.1.val + v1 * q.2.val) % 5 := by
          have := p0.1.isLt; omega
        have hdz : ((p0.2.val + u2 * q.1.val + v2 * q.2.val) % 5 + 5 - p0.2.val) % 5 = (u2 * q.1.val + v2 * q.2.val) % 5 := by
          have := p0.2.isLt; omega
        rw [hdy, hdz]; exact (hinv_lin q.1.val q.2.val q.1.isLt q.2.isLt).1
      · have hdy : ((p0.1.val + u1 * q.1.val + v1 * q.2.val) % 5 + 5 - p0.1.val) % 5 = (u1 * q.1.val + v1 * q.2.val) % 5 := by
          have := p0.1.isLt; omega
        have hdz : ((p0.2.val + u2 * q.1.val + v2 * q.2.val) % 5 + 5 - p0.2.val) % 5 = (u2 * q.1.val + v2 * q.2.val) % 5 := by
          have := p0.2.isLt; omega
        rw [hdy, hdz]; exact (hinv_lin q.1.val q.2.val q.1.isLt q.2.isLt).2.1
    have hinv2 : ∀ q, φ (ψ q) = q := by
      intro q; apply Prod.ext <;> apply Fin.ext <;> dsimp only [φ, ψ]
      · have hlin := (hinv_lin ((q.1.val + 5 - p0.1.val) % 5) ((q.2.val + 5 - p0.2.val) % 5) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))).2.2.1
        rw [Nat.add_assoc, Nat.add_mod p0.1.val, hlin, ← Nat.add_mod]; have := p0.1.isLt; have := q.1.isLt; omega
      · have hlin := (hinv_lin ((q.1.val + 5 - p0.1.val) % 5) ((q.2.val + 5 - p0.2.val) % 5) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))).2.2.2
        rw [Nat.add_assoc, Nat.add_mod p0.2.val, hlin, ← Nat.add_mod]; have := p0.2.isLt; have := q.2.isLt; omega
    let S' : Fin 5 → Fin 5 → Bool := fun y z => S (φ (y, z)).1 (φ (y, z)).2
    have hS'_cnt : countF52 S' = countF52 S := countF52_bijection S' S φ ψ hinv1 hinv2 (fun _ => rfl)
    have hS'_free : Is3APFreeF52 S' := by
      intro y1 z1 y2 z2 hne h1' h2'
      have hne' : (φ (y1, z1)).1 ≠ (φ (y2, z2)).1 ∨ (φ (y1, z1)).2 ≠ (φ (y2, z2)).2 := by
        by_cases hc : (φ (y1, z1)).1 = (φ (y2, z2)).1
        · right; intro hz
          have hpeq : φ (y1, z1) = φ (y2, z2) := Prod.ext hc hz
          have hqeq := congrArg ψ hpeq; rw [hinv1, hinv1] at hqeq
          rcases hne with h | h; exact h (congrArg Prod.fst hqeq); exact h (congrArg Prod.snd hqeq)
        · left; exact hc
      have hbad := hS (φ (y1, z1)).1 (φ (y1, z1)).2 (φ (y2, z2)).1 (φ (y2, z2)).2 hne' h1' h2'
      have hφ3 : φ (⟨(2 * y2.val + 5 - y1.val) % 5, Nat.mod_lt _ (by decide)⟩,
                     ⟨(2 * z2.val + 5 - z1.val) % 5, Nat.mod_lt _ (by decide)⟩) =
          (⟨(2 * (φ (y2, z2)).1.val + 5 - (φ (y1, z1)).1.val) % 5, Nat.mod_lt _ (by decide)⟩,
           ⟨(2 * (φ (y2, z2)).2.val + 5 - (φ (y1, z1)).2.val) % 5, Nat.mod_lt _ (by decide)⟩) := by
        apply Prod.ext <;> apply Fin.ext <;> dsimp only [φ]
        · exact affine_3ap_mod5 p0.1.val u1 v1 y1.val y2.val z1.val z2.val y1.isLt y2.isLt z1.isLt z2.isLt
        · exact affine_3ap_mod5 p0.2.val u2 v2 y1.val y2.val z1.val z2.val y1.isLt y2.isLt z1.isLt z2.isLt
      dsimp only [S']; rw [hφ3]; exact hbad
    have h00' : S' ⟨0, by decide⟩ ⟨0, by decide⟩ = true := by
      dsimp only [S', φ]; simp only [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt p0.1.isLt, Nat.mod_eq_of_lt p0.2.isLt]; exact h0
    have h01' : S' ⟨0, by decide⟩ ⟨1, by decide⟩ = true := by
      dsimp only [S', φ]
      have h1a : (⟨(p0.1.val + u1 * 0 + v1 * 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = p1.1 := by
        apply Fin.ext; dsimp only [v1]; have := p0.1.isLt; have := p1.1.isLt; omega
      have h1b : (⟨(p0.2.val + u2 * 0 + v2 * 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = p1.2 := by
        apply Fin.ext; dsimp only [v2]; have := p0.2.isLt; have := p1.2.isLt; omega
      rw [h1a, h1b]; exact h1
    have h10' : S' ⟨1, by decide⟩ ⟨0, by decide⟩ = true := by
      dsimp only [S', φ]
      have h2a : (⟨(p0.1.val + u1 * 1 + v1 * 0) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = p2.1 := by
        apply Fin.ext; dsimp only [u1]; have := p0.1.isLt; have := p2.1.isLt; omega
      have h2b : (⟨(p0.2.val + u2 * 1 + v2 * 0) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = p2.2 := by
        apply Fin.ext; dsimp only [u2]; have := p0.2.isLt; have := p2.2.isLt; omega
      rw [h2a, h2b]; exact h2
    obtain ⟨hle6', hseed'⟩ := f52_pinned_master S' hS'_free h00' h01' h10'
    refine ⟨by omega, fun h6 => ?_⟩
    have hmem_seed : maskF52 S' ∈ f52Seed10 := hseed' (by omega)
    have htr_S' : f52TransInReps1 (maskF52 S') = true := List.all_eq_true.mp f52_orbit_certs_ok.1 _ hmem_seed
    -- Express `maskF52 S = f52Shift (f52ApplyLin (maskF52 S') u1 v1 u2 v2) p0.1.val p0.2.val`!
    have hmask_eq : maskF52 S = f52Shift (f52ApplyLin (maskF52 S') u1 v1 u2 v2) p0.1.val p0.2.val := by
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 25
      · apply Bool.eq_iff_iff.mpr
        rw [f52Shift_testBit]
        have h5 : 5 * (k / 5) + k % 5 = k := Nat.div_add_mod k 5
        have htbS := maskF52_testBit S ⟨k / 5, by omega⟩ ⟨k % 5, Nat.mod_lt _ (by decide)⟩
        dsimp only at htbS; rw [h5] at htbS; rw [htbS]
        constructor
        · intro hSk
          let q := ψ (⟨k / 5, by omega⟩, ⟨k % 5, Nat.mod_lt _ (by decide)⟩)
          have hφq : φ q = (⟨k / 5, by omega⟩, ⟨k % 5, Nat.mod_lt _ (by decide)⟩) := hinv2 _
          have hSq : S' q.1 q.2 = true := by dsimp only [S']; rw [hφq]; exact hSk
          let r := 5 * ((u1 * q.1.val + v1 * q.2.val) % 5) + (u2 * q.1.val + v2 * q.2.val) % 5
          have hr : r < 25 := by
            have := Nat.mod_lt (u1 * q.1.val + v1 * q.2.val) (by decide : 0 < 5)
            have := Nat.mod_lt (u2 * q.1.val + v2 * q.2.val) (by decide : 0 < 5); omega
          refine ⟨r, hr, (f52ApplyLin_testBit _ _ _ _ _ (maskF52_lt S') r hr).mpr ?_, ?_⟩
          · let iq := 5 * q.1.val + q.2.val
            have hiq : iq < 25 := by have := q.1.isLt; have := q.2.isLt; omega
            have hq1 : iq / 5 = q.1.val := by dsimp only [iq]; have := q.2.isLt; omega
            have hq2 : iq % 5 = q.2.val := by dsimp only [iq]; have := q.2.isLt; omega
            refine ⟨iq, hiq, by dsimp only [iq]; rw [maskF52_testBit S' q.1 q.2]; exact hSq, ?_⟩
            rw [hq1, hq2]
          · have hry : r / 5 = (u1 * q.1.val + v1 * q.2.val) % 5 := by dsimp only [r]; have := Nat.mod_lt (u2 * q.1.val + v2 * q.2.val) (by decide : 0 < 5); omega
            have hrz : r % 5 = (u2 * q.1.val + v2 * q.2.val) % 5 := by dsimp only [r]; have := Nat.mod_lt (u2 * q.1.val + v2 * q.2.val) (by decide : 0 < 5); omega
            rw [hry, hrz, mod5_add_left, mod5_add_left]
            have hk1 := congrArg (fun p => p.1.val) hφq
            have hk2 := congrArg (fun p => p.2.val) hφq
            dsimp only [φ] at hk1 hk2
            have he1 : (u1 * q.1.val + v1 * q.2.val + p0.1.val) % 5 = k / 5 := by rw [← hk1]; congr 1; omega
            have he2 : (u2 * q.1.val + v2 * q.2.val + p0.2.val) % 5 = k % 5 := by rw [← hk2]; congr 1; omega
            rw [he1, he2]; omega
        · rintro ⟨r, hr, hmr, heq⟩
          rw [f52ApplyLin_testBit _ _ _ _ _ (maskF52_lt S') r hr] at hmr
          rcases hmr with ⟨i, hi, hmi, hreq⟩
          have h5i : 5 * (i / 5) + i % 5 = i := Nat.div_add_mod i 5
          have htb' := maskF52_testBit S' ⟨i / 5, by omega⟩ ⟨i % 5, Nat.mod_lt _ (by decide)⟩
          dsimp only at htb'; rw [h5i] at htb'; rw [htb'] at hmi
          have hry : r / 5 = (u1 * (i / 5) + v1 * (i % 5)) % 5 := by have := Nat.mod_lt (u2 * (i / 5) + v2 * (i % 5)) (by decide : 0 < 5); omega
          have hrz : r % 5 = (u2 * (i / 5) + v2 * (i % 5)) % 5 := by have := Nat.mod_lt (u2 * (i / 5) + v2 * (i % 5)) (by decide : 0 < 5); omega
          rw [hry, hrz, mod5_add_left, mod5_add_left] at heq
          have hk1 : (⟨k / 5, by omega⟩ : Fin 5) = (φ (⟨i / 5, by omega⟩, ⟨i % 5, Nat.mod_lt _ (by decide)⟩)).1 := by
            apply Fin.ext; dsimp only [φ]
            have h1_ : (u1 * (i / 5) + v1 * (i % 5) + p0.1.val) % 5 = (p0.1.val + u1 * (i / 5) + v1 * (i % 5)) % 5 := by congr 1; omega
            rw [← h1_]; have := Nat.mod_lt (u2 * (i / 5) + v2 * (i % 5) + p0.2.val) (by decide : 0 < 5); omega
          have hk2 : (⟨k % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = (φ (⟨i / 5, by omega⟩, ⟨i % 5, Nat.mod_lt _ (by decide)⟩)).2 := by
            apply Fin.ext; dsimp only [φ]
            have h2_ : (u2 * (i / 5) + v2 * (i % 5) + p0.2.val) % 5 = (p0.2.val + u2 * (i / 5) + v2 * (i % 5)) % 5 := by congr 1; omega
            rw [← h2_]; have := Nat.mod_lt (u2 * (i / 5) + v2 * (i % 5) + p0.2.val) (by decide : 0 < 5); omega
          rw [hk1, hk2]; exact hmi
      · have hpow : 2 ^ 25 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (maskF52_lt S) hpow),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (f52Shift_lt ..) hpow)]
    -- Apply `gl2Word_ok` induction to show `f52TransInReps1 (f52ApplyLin (maskF52 S') u1 v1 u2 v2) = true`!
    have hword_eq : evalGL2Word (gl2Word u1 v1 u2 v2) = (u1, v1, u2, v2) := by
      have h1' := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp gl2Word_ok
        u1 (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
        v1 (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
        u2 (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
        v2 (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
      have hbf : ((u1 * v2 + 4 * v1 * u2) % 5 == 0) = false := beq_false_of_ne hdet
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h1'; exact h1'
    have hword_ind : ∀ w : List Nat,
        let M := evalGL2Word w
        f52TransInReps1 (f52ApplyLin (maskF52 S') M.1 M.2.1 M.2.2.1 M.2.2.2) = true := by
      intro w; induction w with
      | nil => dsimp only [evalGL2Word]; rw [f52ApplyLin_id _ (maskF52_lt S')]; exact htr_S'
      | cons g gs ih =>
        dsimp only [evalGL2Word]; rw [← f52ApplyLin_comp _ (gl2Gen g) (evalGL2Word gs) (maskF52_lt S')]
        exact f52_transInReps1_of_gen (f52ApplyLin_lt ..) ih
    have hlin_tr := hword_ind (gl2Word u1 v1 u2 v2)
    rw [hword_eq] at hlin_tr
    have htr_S : f52TransInReps1 (maskF52 S) = true := by
      rw [hmask_eq]
      unfold f52TransInReps1 at hlin_tr ⊢
      simp only [List.any_eq_true, List.mem_range, List.contains_eq_mem, decide_eq_true_eq] at hlin_tr ⊢
      rcases hlin_tr with ⟨y0, hy0, z0, hz0, hmem⟩
      refine ⟨(y0 + 5 - p0.1.val) % 5, Nat.mod_lt _ (by decide), (z0 + 5 - p0.2.val) % 5, Nat.mod_lt _ (by decide), ?_⟩
      rw [f52Shift_comp _ _ _ _ _ (f52ApplyLin_lt ..)]
      have hy_eq : (p0.1.val + (y0 + 5 - p0.1.val) % 5) % 5 = y0 := by have := p0.1.isLt; omega
      have hz_eq : (p0.2.val + (z0 + 5 - p0.2.val) % 5) % 5 = z0 := by have := p0.2.isLt; omega
      rw [hy_eq, hz_eq]; exact hmem
    -- Extract empty column AND G0-orbit from `htr_S`!
    unfold f52TransInReps1 at htr_S
    simp only [List.any_eq_true, List.mem_range, List.contains_eq_mem, decide_eq_true_eq] at htr_S
    rcases htr_S with ⟨sy, hsy, sz_, hsz_, hmemR1⟩
    refine ⟨?_, ?_, ?_⟩
    · unfold f52TransInReps1; simp only [List.any_eq_true, List.mem_range, List.contains_eq_mem, decide_eq_true_eq]
      exact ⟨sy, hsy, sz_, hsz_, hmemR1⟩
    · have hemp := List.all_eq_true.mp f52_orbit_certs_ok.2.2.2.2.1 _ hmemR1
      unfold f52HasEmptyCol at hemp
      simp only [List.any_eq_true, List.mem_range, List.all_eq_true, Bool.not_eq_true'] at hemp
      rcases hemp with ⟨yr, hyr, hcol0⟩
      refine ⟨⟨(yr + 5 - sy) % 5, Nat.mod_lt _ (by decide)⟩, fun z => ?_⟩
      cases hSz : S ⟨(yr + 5 - sy) % 5, Nat.mod_lt _ (by decide)⟩ z with
      | false => rfl
      | true =>
        exfalso
        let zr := (z.val + sz_) % 5
        have hzr : zr < 5 := Nat.mod_lt _ (by decide)
        have hbit_f := hcol0 zr hzr
        have hbit_t : (f52Shift (maskF52 S) sy sz_).testBit (5 * yr + zr) = true := by
          rw [f52Shift_testBit]
          let idx := 5 * ((yr + 5 - sy) % 5) + z.val
          have hidx : idx < 25 := by have := Nat.mod_lt (yr + 5 - sy) (by decide : 0 < 5); have := z.isLt; omega
          refine ⟨idx, hidx, by dsimp only [idx]; rw [maskF52_testBit S ⟨(yr + 5 - sy) % 5, Nat.mod_lt _ (by decide)⟩ z]; exact hSz, ?_⟩
          have hi1 : idx / 5 = (yr + 5 - sy) % 5 := by dsimp only [idx]; have := z.isLt; omega
          have hi2 : idx % 5 = z.val := by dsimp only [idx]; have := z.isLt; omega
          rw [hi1, hi2]; dsimp only [zr]; congr 1; omega
        rw [hbit_f] at hbit_t; cases hbit_t
    · have hg0 := List.all_eq_true.mp f52_orbit_certs_ok.2.2.2.2.2 _ hmemR1
      unfold f52G0InReps0 at hg0 ⊢
      simp only [List.any_eq_true, List.mem_range, List.contains_eq_mem, decide_eq_true_eq] at hg0 ⊢
      rcases hg0 with ⟨v, hv, t, ht, y1, hy1, z1, hz1, hmemR0⟩
      refine ⟨v, hv, t, ht, (v * sy + y1) % 5, Nat.mod_lt _ (by decide), (v * sz_ + t * sy + z1) % 5, Nat.mod_lt _ (by decide), ?_⟩
      -- Prove `f52ApplyG0 (maskF52 S) v t ((v*sy+y1)%5) ((v*sz_+t*sy+z1)%5) = f52ApplyG0 (f52Shift (maskF52 S) sy sz_) v t y1 z1`!
      have hg0_eq : ∀ (m : Nat), m < 2 ^ 25 →
          f52ApplyG0 (f52Shift m sy sz_) v t y1 z1 =
          f52ApplyG0 m v t ((v * sy + y1) % 5) ((v * sz_ + t * sy + z1) % 5) := by
        intro m hm
        have hg0_shift : ∀ (m' y' z' : Nat), f52ApplyG0 m' v t y' z' = f52Shift (f52ApplyLin m' v 0 t v) y' z' := by
          intro m' y' z'
          have hltG : ∀ (M : Nat), f52ApplyG0 M v t y' z' < 2 ^ 25 := by
            intro M; unfold f52ApplyG0
            have hg : ∀ (L : List Nat) (acc : Nat), acc < 2 ^ 25 →
                (L.foldl (fun acc i => if M.testBit i then acc ||| (1 <<< (5 * ((v * (i / 5) + y') % 5) + ((v * (i % 5) + t * (i / 5) + z') % 5))) else acc) acc) < 2 ^ 25 := by
              intro L; induction L with | nil => intro _ h; exact h | cons x xs ih =>
                intro acc hacc; simp only [List.foldl_cons]; apply ih; split
                · apply Nat.or_lt_two_pow hacc; rw [Nat.shiftLeft_eq, Nat.one_mul]
                  exact Nat.pow_lt_pow_right (by decide) (by have := Nat.mod_lt (v * (x / 5) + y') (by decide : 0 < 5); have := Nat.mod_lt (v * (x % 5) + t * (x / 5) + z') (by decide : 0 < 5); omega)
                · exact hacc
            exact hg (List.range 25) 0 (by decide)
          apply Nat.eq_of_testBit_eq; intro k
          by_cases hk : k < 25
          · apply Bool.eq_iff_iff.mpr
            have hbitG : (f52ApplyG0 m' v t y' z').testBit k = true ↔
                ∃ i < 25, m'.testBit i = true ∧ 5 * ((v * (i / 5) + y') % 5) + ((v * (i % 5) + t * (i / 5) + z') % 5) = k := by
              unfold f52ApplyG0
              have hg : ∀ (L : List Nat) (acc : Nat),
                  ((L.foldl (fun acc i => if m'.testBit i then acc ||| (1 <<< (5 * ((v * (i / 5) + y') % 5) + ((v * (i % 5) + t * (i / 5) + z') % 5))) else acc) acc).testBit k = true ↔
                  acc.testBit k = true ∨ ∃ i ∈ L, m'.testBit i = true ∧ 5 * ((v * (i / 5) + y') % 5) + ((v * (i % 5) + t * (i / 5) + z') % 5) = k) := by
                intro L; induction L with | nil => intro acc; simp | cons x xs ih =>
                  intro acc; simp only [List.foldl_cons, ih]; constructor
                  · rintro (hacc | ⟨i, hi, hmi, heq⟩)
                    · cases hmx : m'.testBit x with
                      | false => simp only [hmx, Bool.false_eq_true, ↓reduceIte] at hacc; exact Or.inl hacc
                      | true =>
                        simp only [hmx, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, testBit_1_shl, decide_eq_true_eq] at hacc
                        rcases hacc with h1 | h2; exact Or.inl h1; exact Or.inr ⟨x, List.mem_cons_self .., hmx, h2.symm⟩
                    · exact Or.inr ⟨i, List.mem_cons_of_mem x hi, hmi, heq⟩
                  · rintro (hacc | ⟨i, hi, hmi, heq⟩)
                    · left; cases hmx : m'.testBit x <;> simp [Nat.testBit_or, hacc]
                    · rcases List.mem_cons.mp hi with rfl | hxs
                      · left; simp only [hmi, ↓reduceIte, Nat.testBit_or, testBit_1_shl, heq, decide_true, Bool.or_true]
                      · exact Or.inr ⟨i, hxs, hmi, heq⟩
              have h := hg (List.range 25) 0
              simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range] at h; exact h
            rw [hbitG, f52Shift_testBit]; constructor
            · rintro ⟨i, hi, hmi, heq⟩
              let r := 5 * ((v * (i / 5) + 0 * (i % 5)) % 5) + (t * (i / 5) + v * (i % 5)) % 5
              have hr : r < 25 := by have := Nat.mod_lt (v * (i / 5) + 0 * (i % 5)) (by decide : 0 < 5); have := Nat.mod_lt (t * (i / 5) + v * (i % 5)) (by decide : 0 < 5); omega
              refine ⟨r, hr, ?_, ?_⟩
              · have h1 : (f52ApplyLin m' v 0 t v).testBit r = true := by
                  unfold f52ApplyLin
                  have hg : ∀ (L : List Nat) (acc : Nat),
                      (acc.testBit r = true ∨ ∃ j ∈ L, m'.testBit j = true ∧ 5 * ((v * (j / 5) + 0 * (j % 5)) % 5) + (t * (j / 5) + v * (j % 5)) % 5 = r) →
                      (L.foldl (fun acc j => if m'.testBit j then acc ||| (1 <<< (5 * ((v * (j / 5) + 0 * (j % 5)) % 5) + ((t * (j / 5) + v * (j % 5)) % 5))) else acc) acc).testBit r = true := by
                    intro L; induction L with | nil => intro acc h; rcases h with h | ⟨_, h, _⟩; exact h; cases h | cons x xs ih =>
                      intro acc h; simp only [List.foldl_cons]; apply ih
                      rcases h with ha | ⟨j, hj, hmj, hjeq⟩
                      · left; cases hmx : m'.testBit x <;> simp [Nat.testBit_or, ha]
                      · rcases List.mem_cons.mp hj with rfl | hxs
                        · left; simp only [hmj, ↓reduceIte, Nat.testBit_or, testBit_1_shl, hjeq, decide_true, Bool.or_true]
                        · exact Or.inr ⟨j, hxs, hmj, hjeq⟩
                  exact hg (List.range 25) 0 (Or.inr ⟨i, List.mem_range.mpr hi, hmi, rfl⟩)
                exact h1
              · have hry : r / 5 = (v * (i / 5)) % 5 := by dsimp only [r]; have := Nat.mod_lt (t * (i / 5) + v * (i % 5)) (by decide : 0 < 5); omega
                have hrz : r % 5 = (t * (i / 5) + v * (i % 5)) % 5 := by dsimp only [r]; have := Nat.mod_lt (t * (i / 5) + v * (i % 5)) (by decide : 0 < 5); omega
                rw [hry, hrz, mod5_add_left, mod5_add_left]
                have hc : v * (i % 5) + t * (i / 5) + z' = t * (i / 5) + v * (i % 5) + z' := by omega
                rw [hc] at heq; exact heq
            · rintro ⟨r, hr, hmr, heq⟩
              have h1 : ∃ i < 25, m'.testBit i = true ∧ 5 * ((v * (i / 5) + 0 * (i % 5)) % 5) + (t * (i / 5) + v * (i % 5)) % 5 = r := by
                unfold f52ApplyLin at hmr
                have hg : ∀ (L : List Nat) (acc : Nat),
                    (L.foldl (fun acc j => if m'.testBit j then acc ||| (1 <<< (5 * ((v * (j / 5) + 0 * (j % 5)) % 5) + ((t * (j / 5) + v * (j % 5)) % 5))) else acc) acc).testBit r = true →
                    acc.testBit r = true ∨ ∃ j ∈ L, m'.testBit j = true ∧ 5 * ((v * (j / 5) + 0 * (j % 5)) % 5) + (t * (j / 5) + v * (j % 5)) % 5 = r := by
                  intro L; induction L with | nil => intro acc h; exact Or.inl h | cons x xs ih =>
                    intro acc h; simp only [List.foldl_cons] at h; rcases ih _ h with ha | ⟨j, hj, hmj, hjeq⟩
                    · cases hmx : m'.testBit x with
                      | false => simp only [hmx, Bool.false_eq_true, ↓reduceIte] at ha; exact Or.inl ha
                      | true =>
                        simp only [hmx, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, testBit_1_shl, decide_eq_true_eq] at ha
                        rcases ha with h1 | h2; exact Or.inl h1; exact Or.inr ⟨x, List.mem_cons_self .., hmx, h2.symm⟩
                    · exact Or.inr ⟨j, List.mem_cons_of_mem x hj, hmj, hjeq⟩
                rcases hg (List.range 25) 0 hmr with h0 | ⟨i, hi, hmi, hieq⟩
                · simp at h0
                · exact ⟨i, List.mem_range.mp hi, hmi, hieq⟩
              rcases h1 with ⟨i, hi, hmi, hreq⟩
              refine ⟨i, hi, hmi, ?_⟩
              have hry : r / 5 = (v * (i / 5)) % 5 := by have := Nat.mod_lt (t * (i / 5) + v * (i % 5)) (by decide : 0 < 5); omega
              have hrz : r % 5 = (t * (i / 5) + v * (i % 5)) % 5 := by have := Nat.mod_lt (t * (i / 5) + v * (i % 5)) (by decide : 0 < 5); omega
              rw [hry, hrz, mod5_add_left, mod5_add_left] at heq
              have hc : v * (i % 5) + t * (i / 5) + z' = t * (i / 5) + v * (i % 5) + z' := by omega
              rw [hc]; exact heq
          · have hpow : 2 ^ 25 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
            rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hltG m') hpow),
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (f52Shift_lt ..) hpow)]
        rw [hg0_shift, hg0_shift, f52ApplyLin_shift m v 0 t v sy sz_ hm, f52Shift_comp _ _ _ _ _ (f52ApplyLin_lt ..)]
        have h1_ : ((v * sy + 0 * sz_) % 5 + y1) % 5 = (v * sy + y1) % 5 := by rw [Nat.zero_mul, Nat.add_zero, mod5_add_left]
        have h2_ : ((t * sy + v * sz_) % 5 + z1) % 5 = (v * sz_ + t * sy + z1) % 5 := by rw [mod5_add_left]; congr 1; omega
        rw [h1_, h2_]
      rw [← hg0_eq (maskF52 S) (maskF52_lt S)]; exact hmemR0

/-! ### Part 7: The Five `Heis_3(𝔽_5)` Automorphisms + Left Shifts + Coset 3-AP-Freeness -/

private theorem heis5_auto_preserves (A : Heis5 → Bool) (hA : Prog3APFree heis5Group (fun p => A p = true))
    (φ ψ : Heis5 → Heis5) (hinv1 : ∀ p, ψ (φ p) = p) (hinv2 : ∀ q, φ (ψ q) = q)
    (hmul : ∀ a b, φ (heis5Group.mul a b) = heis5Group.mul (φ a) (φ b)) :
    countHeis5 (fun p => A (φ p)) = countHeis5 A ∧
    Prog3APFree heis5Group (fun p => A (φ p) = true) := by
  refine ⟨countHeis5_bijection (fun p => A (φ p)) A φ ψ hinv1 hinv2 (fun _ => rfl), ?_⟩
  intro g h hh h1 h2 h3
  have hφ1 : φ heis5Group.one = heis5Group.one := by
    have hmul1 := hmul heis5Group.one heis5Group.one
    rw [heis5Group.one_mul] at hmul1
    have hcancel := congrArg (heis5Group.mul (heis5Group.inv (φ heis5Group.one))) hmul1
    rw [heis5Group.mul_left_inv, ← heis5Group.mul_assoc, heis5Group.mul_left_inv, heis5Group.one_mul] at hcancel
    exact hcancel.symm
  have hne : heis5Group.mul (φ h) (φ h) ≠ heis5Group.one := by
    intro heq; apply hh; rw [← hmul, ← hφ1] at heq
    have := congrArg ψ heq; rw [hinv1, hinv1] at this; exact this
  rw [hmul] at h2; rw [hmul, hmul] at h3
  exact hA (φ g) (φ h) hne h1 h2 h3

private theorem heis5_left_shift_preserves (A : Heis5 → Bool) (hA : Prog3APFree heis5Group (fun p => A p = true))
    (g0 : Heis5) :
    countHeis5 (fun p => A (heis5Group.mul g0 p)) = countHeis5 A ∧
    Prog3APFree heis5Group (fun p => A (heis5Group.mul g0 p) = true) := by
  refine ⟨countHeis5_bijection _ A (heis5Group.mul g0) (heis5Group.mul (heis5Group.inv g0))
    (fun p => by rw [← heis5Group.mul_assoc, heis5Group.mul_left_inv, heis5Group.one_mul])
    (fun q => by
      have hrinv : heis5Group.mul g0 (heis5Group.inv g0) = heis5Group.one := by
        have h1 := heis5Group.mul_left_inv (heis5Group.inv g0)
        have h2 : heis5Group.mul (heis5Group.mul (heis5Group.inv (heis5Group.inv g0)) (heis5Group.inv g0)) g0 =
            heis5Group.inv (heis5Group.inv g0) := by
          rw [heis5Group.mul_assoc, heis5Group.mul_left_inv, heis5Group.mul_one]
        rw [h1, heis5Group.one_mul] at h2
        have h3 := congrArg (fun z => heis5Group.mul z (heis5Group.inv g0)) h2
        rw [h3]; exact h1
      rw [← heis5Group.mul_assoc, hrinv, heis5Group.one_mul])
    (fun _ => rfl), ?_⟩
  intro g h hh h1 h2 h3
  rw [← heis5Group.mul_assoc] at h2
  rw [← heis5Group.mul_assoc, ← heis5Group.mul_assoc] at h3
  exact hA (heis5Group.mul g0 g) h hh h1 h2 h3

private theorem heis5_coset_is3APFree (A : Heis5 → Bool) (hA : Prog3APFree heis5Group (fun p => A p = true))
    (x : Fin 5) : Is3APFreeF52 (fun y z => A (x, y, z)) := by
  intro y1 z1 y2 z2 hne h1 h2
  cases h3 : A (x, ⟨(2 * y2.val + 5 - y1.val) % 5, Nat.mod_lt _ (by decide)⟩,
                   ⟨(2 * z2.val + 5 - z1.val) % 5, Nat.mod_lt _ (by decide)⟩) with
  | false => exact h3
  | true =>
    exfalso
    let b : Fin 5 := ⟨(y2.val + 5 - y1.val) % 5, Nat.mod_lt _ (by decide)⟩
    let c : Fin 5 := ⟨(z2.val + 5 - z1.val + 5 * 5 - x.val * b.val) % 5, Nat.mod_lt _ (by decide)⟩
    let g : Heis5 := (x, y1, z1)
    let h : Heis5 := (⟨0, by decide⟩, b, c)
    have hhh : heis5Group.mul h h ≠ heis5Group.one := by
      intro heq
      have hy0 := congrArg (fun p => p.2.1.val) heq
      have hz0 := congrArg (fun p => p.2.2.val) heq
      dsimp only [heis5Group, h] at hy0 hz0
      have hb0 : b.val = 0 := by have := b.isLt; omega
      have hc0 : c.val = 0 := by have := c.isLt; omega
      rcases hne with hy | hz
      · apply hy; apply Fin.ext; dsimp only [b] at hb0; have := y1.isLt; have := y2.isLt; omega
      · apply hz; apply Fin.ext; dsimp only [c] at hc0; rw [hb0, Nat.mul_zero] at hc0; have := z1.isLt; have := z2.isLt; omega
    have hgh : heis5Group.mul g h = (x, y2, z2) := by
      apply Prod.ext
      · apply Fin.ext; dsimp only [heis5Group, g, h]; simp [Nat.mod_eq_of_lt x.isLt]
      · apply Prod.ext
        · apply Fin.ext; dsimp only [heis5Group, g, h, b]; have := y1.isLt; have := y2.isLt; omega
        · apply Fin.ext; dsimp only [heis5Group, g, h, c]
          have hxb : x.val * b.val ≤ 25 := Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt x.isLt) (Nat.le_of_lt b.isLt)) (by decide)
          have := z1.isLt; have := z2.isLt; omega
    have hgh2 : heis5Group.mul (heis5Group.mul g h) h =
        (x, ⟨(2 * y2.val + 5 - y1.val) % 5, Nat.mod_lt _ (by decide)⟩,
            ⟨(2 * z2.val + 5 - z1.val) % 5, Nat.mod_lt _ (by decide)⟩) := by
      rw [hgh]; apply Prod.ext
      · apply Fin.ext; dsimp only [heis5Group, h]; simp [Nat.mod_eq_of_lt x.isLt]
      · apply Prod.ext
        · apply Fin.ext; dsimp only [heis5Group, h, b]; have := y1.isLt; have := y2.isLt; omega
        · apply Fin.ext; dsimp only [heis5Group, h, c]
          have hxb : x.val * b.val ≤ 25 := Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt x.isLt) (Nat.le_of_lt b.isLt)) (by decide)
          have := z1.isLt; have := z2.isLt; omega
    exact hA g h hhh h1 (by rw [hgh]; exact h2) (by rw [hgh2]; exact h3)

/-- Automorphism 1: Foliation swap `heis5FoilMap m`: maps fiber `y - m*x ≡ c (mod 5)` onto coset `C_c`! -/
def heis5FoilMap (m : Fin 5) (p : Heis5) : Heis5 :=
  (⟨(p.2.1.val + (5 - m.val) * p.1.val) % 5, Nat.mod_lt _ (by decide)⟩,
   ⟨(4 * p.1.val) % 5, Nat.mod_lt _ (by decide)⟩,
   ⟨(p.2.2.val + 3 * m.val * p.1.val * p.1.val + 4 * p.1.val * p.2.1.val) % 5, Nat.mod_lt _ (by decide)⟩)

def heis5FoilInv (m : Fin 5) (q : Heis5) : Heis5 :=
  let x := (4 * q.2.1.val) % 5
  let y := (q.1.val + m.val * x) % 5
  (⟨x, Nat.mod_lt _ (by decide)⟩,
   ⟨y, Nat.mod_lt _ (by decide)⟩,
   ⟨(q.2.2.val + 2 * m.val * x * x + x * y) % 5, Nat.mod_lt _ (by decide)⟩)

private theorem heis5Foil_check :
    (List.range 5).all (fun m =>
      (List.range 5).all (fun x => (List.range 5).all (fun y =>
        let x' := (y + (5 - m) * x) % 5
        let y' := (4 * x) % 5
        let rx := (4 * y') % 5
        let ry := (x' + m * rx) % 5
        (rx == x) && (ry == y) &&
        ((3 * m * x * x + 4 * x * y + 2 * m * rx * rx + rx * ry) % 5 == 0) &&
        ((3 * m * (4 * y % 5) * (4 * y % 5) + 4 * (4 * y % 5) * ((x + m * (4 * y % 5)) % 5) + 2 * m * (4 * y % 5) * (4 * y % 5) + (4 * y % 5) * ((x + m * (4 * y % 5)) % 5)) % 5 == 0) &&
        (List.range 5).all (fun x2 => (List.range 5).all (fun y2 =>
          let x12 := (x + x2) % 5
          let y12 := (y + y2) % 5
          ((x * y2 + 3 * m * x12 * x12 + 4 * x12 * y12) % 5 ==
           (3 * m * x * x + 4 * x * y + 3 * m * x2 * x2 + 4 * x2 * y2 + x' * ((4 * x2) % 5)) % 5)))))) = true := by
  decide +kernel

private theorem heis5Foil_preserves (m : Fin 5) (A : Heis5 → Bool) (hA : Prog3APFree heis5Group (fun p => A p = true)) :
    countHeis5 (fun p => A (heis5FoilInv m p)) = countHeis5 A ∧
    Prog3APFree heis5Group (fun p => A (heis5FoilInv m p) = true) := by
  have hinv1 : ∀ p, heis5FoilInv m (heis5FoilMap m p) = p := by
    intro p
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp heis5Foil_check
      m.val (List.mem_range.mpr m.isLt)) p.1.val (List.mem_range.mpr p.1.isLt)) p.2.1.val (List.mem_range.mpr p.2.1.isLt)
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    apply Prod.ext
    · apply Fin.ext; exact h1.1.1.1.1
    · apply Prod.ext
      · apply Fin.ext; exact h1.1.1.1.2
      · apply Fin.ext; dsimp only [heis5FoilInv, heis5FoilMap]
        have hz0 := h1.1.1.2
        have heq : 3 * m.val * p.1.val * p.1.val + (4 * p.1.val * p.2.1.val + (2 * m.val * (4 * (4 * p.1.val % 5) % 5) * (4 * (4 * p.1.val % 5) % 5) + (4 * (4 * p.1.val % 5) % 5) * (((p.2.1.val + (5 - m.val) * p.1.val) % 5 + m.val * (4 * (4 * p.1.val % 5) % 5)) % 5))) =
            3 * m.val * p.1.val * p.1.val + 4 * p.1.val * p.2.1.val + 2 * m.val * (4 * (4 * p.1.val % 5) % 5) * (4 * (4 * p.1.val % 5) % 5) + (4 * (4 * p.1.val % 5) % 5) * (((p.2.1.val + (5 - m.val) * p.1.val) % 5 + m.val * (4 * (4 * p.1.val % 5) % 5)) % 5) := by omega
        calc ((p.2.2.val + 3 * m.val * p.1.val * p.1.val + 4 * p.1.val * p.2.1.val) % 5 +
              2 * m.val * (4 * (4 * p.1.val % 5) % 5) * (4 * (4 * p.1.val % 5) % 5) +
              (4 * (4 * p.1.val % 5) % 5) * (((p.2.1.val + (5 - m.val) * p.1.val) % 5 + m.val * (4 * (4 * p.1.val % 5) % 5)) % 5)) % 5
            = (p.2.2.val + (3 * m.val * p.1.val * p.1.val + (4 * p.1.val * p.2.1.val + (2 * m.val * (4 * (4 * p.1.val % 5) % 5) * (4 * (4 * p.1.val % 5) % 5) + (4 * (4 * p.1.val % 5) % 5) * (((p.2.1.val + (5 - m.val) * p.1.val) % 5 + m.val * (4 * (4 * p.1.val % 5) % 5)) % 5))))) % 5 := by
                rw [mod5_add_left2]; congr 1; omega
          _ = (p.2.2.val % 5 + 0) % 5 := by rw [heq, Nat.add_mod p.2.2.val, hz0]
          _ = p.2.2.val := by rw [Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt p.2.2.isLt]
  have hinv2 : ∀ q, heis5FoilMap m (heis5FoilInv m q) = q := by
    intro q
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp heis5Foil_check
      m.val (List.mem_range.mpr m.isLt)) q.1.val (List.mem_range.mpr q.1.isLt)) q.2.1.val (List.mem_range.mpr q.2.1.isLt)
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    apply Prod.ext
    · apply Fin.ext; dsimp only [heis5FoilMap, heis5FoilInv]; rw [mod5_add_left]
      have h5 : q.1.val + m.val * (4 * q.2.1.val % 5) + (5 - m.val) * (4 * q.2.1.val % 5) = q.1.val + 5 * (4 * q.2.1.val % 5) := by
        have : m.val * (4 * q.2.1.val % 5) + (5 - m.val) * (4 * q.2.1.val % 5) = 5 * (4 * q.2.1.val % 5) := by
          rw [← Nat.add_mul, Nat.add_sub_of_le (by have := m.isLt; omega)]
        omega
      rw [h5, Nat.mul_comm 5, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.1.isLt]
    · apply Prod.ext
      · apply Fin.ext; dsimp only [heis5FoilMap, heis5FoilInv]; have := q.2.1.isLt; omega
      · apply Fin.ext; dsimp only [heis5FoilMap, heis5FoilInv]
        have hz0 := h1.1.2
        have hsw : 2 * m.val * (4 * q.2.1.val % 5) * (4 * q.2.1.val % 5) + ((4 * q.2.1.val % 5) * ((q.1.val + m.val * (4 * q.2.1.val % 5)) % 5) + (3 * m.val * (4 * q.2.1.val % 5) * (4 * q.2.1.val % 5) + 4 * (4 * q.2.1.val % 5) * ((q.1.val + m.val * (4 * q.2.1.val % 5)) % 5))) =
            3 * m.val * (4 * q.2.1.val % 5) * (4 * q.2.1.val % 5) + 4 * (4 * q.2.1.val % 5) * ((q.1.val + m.val * (4 * q.2.1.val % 5)) % 5) + 2 * m.val * (4 * q.2.1.val % 5) * (4 * q.2.1.val % 5) + (4 * q.2.1.val % 5) * ((q.1.val + m.val * (4 * q.2.1.val % 5)) % 5) := by omega
        calc ((q.2.2.val + 2 * m.val * (4 * q.2.1.val % 5) * (4 * q.2.1.val % 5) + (4 * q.2.1.val % 5) * ((q.1.val + m.val * (4 * q.2.1.val % 5)) % 5)) % 5 +
              3 * m.val * (4 * q.2.1.val % 5) * (4 * q.2.1.val % 5) + 4 * (4 * q.2.1.val % 5) * ((q.1.val + m.val * (4 * q.2.1.val % 5)) % 5)) % 5
            = (q.2.2.val + (2 * m.val * (4 * q.2.1.val % 5) * (4 * q.2.1.val % 5) + ((4 * q.2.1.val % 5) * ((q.1.val + m.val * (4 * q.2.1.val % 5)) % 5) + (3 * m.val * (4 * q.2.1.val % 5) * (4 * q.2.1.val % 5) + 4 * (4 * q.2.1.val % 5) * ((q.1.val + m.val * (4 * q.2.1.val % 5)) % 5))))) % 5 := by
                rw [mod5_add_left2]; congr 1; omega
          _ = (q.2.2.val % 5 + 0) % 5 := by rw [hsw, Nat.add_mod q.2.2.val, hz0]
          _ = q.2.2.val := by rw [Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt q.2.2.isLt]
  have hmul : ∀ a b, heis5FoilMap m (heis5Group.mul a b) = heis5Group.mul (heis5FoilMap m a) (heis5FoilMap m b) := by
    intro a b
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp heis5Foil_check
      m.val (List.mem_range.mpr m.isLt)) a.1.val (List.mem_range.mpr a.1.isLt)) a.2.1.val (List.mem_range.mpr a.2.1.isLt)
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1.2 b.1.val (List.mem_range.mpr b.1.isLt)) b.2.1.val (List.mem_range.mpr b.2.1.isLt)
    have h2' := beq_iff_eq.mp h2
    apply Prod.ext
    · apply Fin.ext; dsimp only [heis5FoilMap, heis5Group]
      rw [mod5_add_both, Nat.add_mod ((a.2.1.val + b.2.1.val) % 5), Nat.mod_mod, mod5_mul_right, ← Nat.add_mod, Nat.mul_add]
      congr 1; omega
    · apply Prod.ext
      · apply Fin.ext; dsimp only [heis5FoilMap, heis5Group]
        rw [mod5_mul_right, mod5_add_both, Nat.mul_add]
      · apply Fin.ext; dsimp only [heis5FoilMap, heis5Group]
        have hL : ((a.2.2.val + b.2.2.val + a.1.val * b.2.1.val) % 5 +
            3 * m.val * ((a.1.val + b.1.val) % 5) * ((a.1.val + b.1.val) % 5) +
            4 * ((a.1.val + b.1.val) % 5) * ((a.2.1.val + b.2.1.val) % 5)) % 5 =
            ((a.2.2.val + b.2.2.val) % 5 +
             (a.1.val * b.2.1.val + 3 * m.val * ((a.1.val + b.1.val) % 5) * ((a.1.val + b.1.val) % 5) +
              4 * ((a.1.val + b.1.val) % 5) * ((a.2.1.val + b.2.1.val) % 5)) % 5) % 5 := by
          rw [mod5_add_left2, ← Nat.add_mod]; congr 1; omega
        have hR : ((a.2.2.val + 3 * m.val * a.1.val * a.1.val + 4 * a.1.val * a.2.1.val) % 5 +
            (b.2.2.val + 3 * m.val * b.1.val * b.1.val + 4 * b.1.val * b.2.1.val) % 5 +
            (a.2.1.val + (5 - m.val) * a.1.val) % 5 * (4 * b.1.val % 5)) % 5 =
            ((a.2.2.val + b.2.2.val) % 5 +
             (3 * m.val * a.1.val * a.1.val + 4 * a.1.val * a.2.1.val +
              3 * m.val * b.1.val * b.1.val + 4 * b.1.val * b.2.1.val +
              (a.2.1.val + (5 - m.val) * a.1.val) % 5 * (4 * b.1.val % 5)) % 5) % 5 := by
          rw [mod5_add_both_left, ← Nat.add_mod]; congr 1; omega
        rw [hL, hR, h2']
  have hmul_inv : ∀ a b, heis5FoilInv m (heis5Group.mul a b) = heis5Group.mul (heis5FoilInv m a) (heis5FoilInv m b) := by
    intro a b
    have := congrArg (heis5FoilInv m) (hmul (heis5FoilInv m a) (heis5FoilInv m b))
    rw [hinv2, hinv2, hinv1] at this; exact this.symm
  exact heis5_auto_preserves A hA (heis5FoilInv m) (heis5FoilMap m) hinv2 hinv1 hmul_inv

/-- Automorphism 2: `heis5ScaleX u` (`u ∈ 1..4`): `(x, y, z) ↦ (u*x, y, u*z)`! -/
def heis5ScaleX (u : Nat) (p : Heis5) : Heis5 :=
  (⟨(u * p.1.val) % 5, Nat.mod_lt _ (by decide)⟩, p.2.1, ⟨(u * p.2.2.val) % 5, Nat.mod_lt _ (by decide)⟩)

private theorem heis5ScaleX_preserves (u : Nat) (hu : u ∈ ([1, 2, 3, 4] : List Nat))
    (A : Heis5 → Bool) (hA : Prog3APFree heis5Group (fun p => A p = true)) :
    countHeis5 (fun p => A (heis5ScaleX u p)) = countHeis5 A ∧
    Prog3APFree heis5Group (fun p => A (heis5ScaleX u p) = true) := by
  let ui := inv5 u
  have hu_cases : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by simpa using hu
  have hinv1 : ∀ p, heis5ScaleX ui (heis5ScaleX u p) = p := by
    intro p; apply Prod.ext
    · apply Fin.ext; dsimp only [heis5ScaleX, ui]; have := p.1.isLt; rcases hu_cases with rfl | rfl | rfl | rfl <;> (simp only [inv5]; omega)
    · apply Prod.ext; rfl
      apply Fin.ext; dsimp only [heis5ScaleX, ui]; have := p.2.2.isLt; rcases hu_cases with rfl | rfl | rfl | rfl <;> (simp only [inv5]; omega)
  have hinv2 : ∀ q, heis5ScaleX u (heis5ScaleX ui q) = q := by
    intro q; apply Prod.ext
    · apply Fin.ext; dsimp only [heis5ScaleX, ui]; have := q.1.isLt; rcases hu_cases with rfl | rfl | rfl | rfl <;> (simp only [inv5]; omega)
    · apply Prod.ext; rfl
      apply Fin.ext; dsimp only [heis5ScaleX, ui]; have := q.2.2.isLt; rcases hu_cases with rfl | rfl | rfl | rfl <;> (simp only [inv5]; omega)
  have hmul : ∀ a b, heis5ScaleX u (heis5Group.mul a b) = heis5Group.mul (heis5ScaleX u a) (heis5ScaleX u b) := by
    intro a b; apply Prod.ext
    · apply Fin.ext; dsimp only [heis5ScaleX, heis5Group]; rw [mod5_mul_right, Nat.mul_add, Nat.add_mod (u * a.1.val), ← Nat.mod_mod (u * a.1.val) 5, ← Nat.mod_mod (u * b.1.val) 5, ← Nat.add_mod]
    · apply Prod.ext; rfl
      apply Fin.ext; dsimp only [heis5ScaleX, heis5Group]
      rw [mod5_mul_right, Nat.mul_add, Nat.mul_add]
      have hR : ((u * a.2.2.val) % 5 + (u * b.2.2.val) % 5 + (u * a.1.val) % 5 * b.2.1.val) % 5 =
          (u * a.2.2.val + u * b.2.2.val + u * a.1.val * b.2.1.val) % 5 := by
        rw [Nat.add_mod ((u * a.2.2.val) % 5 + (u * b.2.2.val) % 5) ((u * a.1.val) % 5 * b.2.1.val) 5,
            mod5_add_both (u * a.2.2.val) (u * b.2.2.val), mod5_mul_left (u * a.1.val) b.2.1.val,
            ← Nat.add_mod (u * a.2.2.val + u * b.2.2.val) (u * a.1.val * b.2.1.val) 5]
      rw [hR]; congr 1; ac_rfl
  exact heis5_auto_preserves A hA (heis5ScaleX u) (heis5ScaleX ui) hinv1 hinv2 hmul

/-- Automorphism 3 (`G0` coset-stabilizer fixing EVERY `C_x` setwise!):
    `(x, y, z) ↦ (x, v*y, v*z + t*y)` (`v ∈ 1..4`, `t ∈ 0..4`)! -/
def heis5G0Auto (v t : Nat) (p : Heis5) : Heis5 :=
  (p.1, ⟨(v * p.2.1.val) % 5, Nat.mod_lt _ (by decide)⟩,
   ⟨(v * p.2.2.val + t * p.2.1.val) % 5, Nat.mod_lt _ (by decide)⟩)

private theorem heis5G0Auto_preserves (v t : Nat) (hv : v ∈ ([1, 2, 3, 4] : List Nat)) (ht : t < 5)
    (A : Heis5 → Bool) (hA : Prog3APFree heis5Group (fun p => A p = true)) :
    countHeis5 (fun p => A (heis5G0Auto v t p)) = countHeis5 A ∧
    Prog3APFree heis5Group (fun p => A (heis5G0Auto v t p) = true) := by
  let vi := inv5 v
  let ti := (vi * ((5 - t) * vi % 5)) % 5
  have hchk := fun y z (hy : y < 5) (hz : z < 5) =>
    List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp heis5G0_lin_inv_check
      v hv) t (List.mem_range.mpr ht)) y (List.mem_range.mpr hy)) z (List.mem_range.mpr hz)
  have hinv1 : ∀ p, heis5G0Auto vi ti (heis5G0Auto v t p) = p := by
    intro p
    have h1 := hchk p.2.1.val p.2.2.val p.2.1.isLt p.2.2.isLt
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    apply Prod.ext; rfl; apply Prod.ext
    · apply Fin.ext; exact h1.1.1.1
    · apply Fin.ext; exact h1.1.1.2
  have hinv2 : ∀ q, heis5G0Auto v t (heis5G0Auto vi ti q) = q := by
    intro q
    have h1 := hchk q.2.1.val q.2.2.val q.2.1.isLt q.2.2.isLt
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    apply Prod.ext; rfl; apply Prod.ext
    · apply Fin.ext; exact h1.1.2
    · apply Fin.ext; exact h1.2
  have hmul : ∀ a b, heis5G0Auto v t (heis5Group.mul a b) = heis5Group.mul (heis5G0Auto v t a) (heis5G0Auto v t b) := by
    intro a b; apply Prod.ext; rfl; apply Prod.ext
    · apply Fin.ext; dsimp only [heis5G0Auto, heis5Group]
      rw [mod5_mul_right, Nat.mul_add, mod5_add_both]
    · apply Fin.ext; dsimp only [heis5G0Auto, heis5Group]
      rw [Nat.add_mod (v * _), mod5_mul_right, mod5_mul_right, ← Nat.add_mod, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have hR : ((v * a.2.2.val + t * a.2.1.val) % 5 + (v * b.2.2.val + t * b.2.1.val) % 5 + a.1.val * ((v * b.2.1.val) % 5)) % 5 =
          (v * a.2.2.val + t * a.2.1.val + (v * b.2.2.val + t * b.2.1.val) + a.1.val * (v * b.2.1.val)) % 5 := by
        rw [Nat.add_mod ((v * a.2.2.val + t * a.2.1.val) % 5 + (v * b.2.2.val + t * b.2.1.val) % 5) (a.1.val * ((v * b.2.1.val) % 5)) 5,
            mod5_add_both (v * a.2.2.val + t * a.2.1.val) (v * b.2.2.val + t * b.2.1.val),
            mod5_mul_right a.1.val (v * b.2.1.val),
            ← Nat.add_mod (v * a.2.2.val + t * a.2.1.val + (v * b.2.2.val + t * b.2.1.val)) (a.1.val * (v * b.2.1.val)) 5]
      rw [hR]; congr 1; ac_rfl
  exact heis5_auto_preserves A hA (heis5G0Auto v t) (heis5G0Auto vi ti) hinv1 hinv2 hmul

/-- Automorphism 4 (`heis5Psi k s`): **IDENTITY on `C_0`**, acts as **ALL 25 translations on `C_1`**!
    `(x, y, z) ↦ (x, y + k*x, z + s*x + 3*k*x^2)`! -/
def heis5Psi (k s : Nat) (p : Heis5) : Heis5 :=
  (p.1, ⟨(p.2.1.val + k * p.1.val) % 5, Nat.mod_lt _ (by decide)⟩,
   ⟨(p.2.2.val + s * p.1.val + 3 * k * p.1.val * p.1.val) % 5, Nat.mod_lt _ (by decide)⟩)

private theorem heis5Psi_preserves (k s : Nat) (hk : k < 5) (hs : s < 5)
    (A : Heis5 → Bool) (hA : Prog3APFree heis5Group (fun p => A p = true)) :
    countHeis5 (fun p => A (heis5Psi k s p)) = countHeis5 A ∧
    Prog3APFree heis5Group (fun p => A (heis5Psi k s p) = true) := by
  let ki := (5 - k) % 5
  let si := (5 - s) % 5
  have hinv_z : ∀ x : Nat, x < 5 → (s * x + 3 * k * x * x + (si * x + 3 * ki * x * x)) % 5 = 0 := by
    intro x hx
    have hchk : (List.range 5).all (fun k' => (List.range 5).all (fun s' => (List.range 5).all (fun x' =>
        (s' * x' + 3 * k' * x' * x' + ((5 - s') % 5 * x' + 3 * ((5 - k') % 5) * x' * x')) % 5 == 0))) = true := by decide +kernel
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk k (List.mem_range.mpr hk)) s (List.mem_range.mpr hs)) x (List.mem_range.mpr hx))
  have hinv1 : ∀ p, heis5Psi ki si (heis5Psi k s p) = p := by
    intro p; apply Prod.ext; rfl; apply Prod.ext
    · apply Fin.ext; dsimp only [heis5Psi, ki]; rw [mod5_add_left, Nat.add_assoc, ← Nat.add_mul]
      have hk5 : k + (5 - k) % 5 = 0 ∨ k + (5 - k) % 5 = 5 := by omega
      rcases hk5 with h | h <;> rw [h]
      · simp [Nat.mod_eq_of_lt p.2.1.isLt]
      · rw [Nat.mul_comm 5, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.1.isLt]
    · apply Fin.ext; dsimp only [heis5Psi, ki, si]
      have hL1 : ((p.2.2.val + s * p.1.val + 3 * k * p.1.val * p.1.val) % 5 + si * p.1.val + 3 * ki * p.1.val * p.1.val) % 5 =
          (p.2.2.val + (s * p.1.val + 3 * k * p.1.val * p.1.val + (si * p.1.val + 3 * ki * p.1.val * p.1.val))) % 5 := by
        rw [mod5_add_left2]; congr 1; omega
      rw [hL1, Nat.add_mod p.2.2.val, hinv_z p.1.val p.1.isLt, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt p.2.2.isLt]
  have hinv2 : ∀ q, heis5Psi k s (heis5Psi ki si q) = q := by
    intro q; apply Prod.ext; rfl; apply Prod.ext
    · apply Fin.ext; dsimp only [heis5Psi, ki]; rw [mod5_add_left, Nat.add_assoc, ← Nat.add_mul]
      have hk5 : (5 - k) % 5 + k = 0 ∨ (5 - k) % 5 + k = 5 := by omega
      rcases hk5 with h | h <;> rw [h]
      · simp [Nat.mod_eq_of_lt q.2.1.isLt]
      · rw [Nat.mul_comm 5, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.2.1.isLt]
    · apply Fin.ext; dsimp only [heis5Psi, ki, si]
      have hL1 : ((q.2.2.val + si * q.1.val + 3 * ki * q.1.val * q.1.val) % 5 + s * q.1.val + 3 * k * q.1.val * q.1.val) % 5 =
          (q.2.2.val + (s * q.1.val + 3 * k * q.1.val * q.1.val + (si * q.1.val + 3 * ki * q.1.val * q.1.val))) % 5 := by
        rw [mod5_add_left2]; congr 1; omega
      rw [hL1, Nat.add_mod q.2.2.val, hinv_z q.1.val q.1.isLt, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt q.2.2.isLt]
  have hmul : ∀ a b, heis5Psi k s (heis5Group.mul a b) = heis5Group.mul (heis5Psi k s a) (heis5Psi k s b) := by
    intro a b; apply Prod.ext; rfl; apply Prod.ext
    · apply Fin.ext; dsimp only [heis5Psi, heis5Group]
      rw [Nat.add_mod (_ % 5), Nat.mod_mod, mod5_mul_right, ← Nat.add_mod, Nat.mul_add, mod5_add_both]; congr 1; omega
    · apply Fin.ext; dsimp only [heis5Psi, heis5Group]
      have hquad : ∀ x1 x2 : Nat, x1 < 5 → x2 < 5 →
          (3 * k * ((x1 + x2) % 5) * ((x1 + x2) % 5)) % 5 = (3 * k * x1 * x1 + 3 * k * x2 * x2 + x1 * (k * x2)) % 5 := by
        intro x1 x2 hx1 hx2
        have hchk : (List.range 5).all (fun k' => (List.range 5).all (fun a' => (List.range 5).all (fun b' =>
            (3 * k' * ((a' + b') % 5) * ((a' + b') % 5)) % 5 == (3 * k' * a' * a' + 3 * k' * b' * b' + a' * (k' * b')) % 5))) = true := by decide +kernel
        exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk k (List.mem_range.mpr hk)) x1 (List.mem_range.mpr hx1)) x2 (List.mem_range.mpr hx2))
      have hL : ((a.2.2.val + b.2.2.val + a.1.val * b.2.1.val) % 5 + s * ((a.1.val + b.1.val) % 5) +
          3 * k * ((a.1.val + b.1.val) % 5) * ((a.1.val + b.1.val) % 5)) % 5 =
          (a.2.2.val + b.2.2.val + a.1.val * b.2.1.val + s * (a.1.val + b.1.val) +
           (3 * k * a.1.val * a.1.val + 3 * k * b.1.val * b.1.val + a.1.val * (k * b.1.val))) % 5 := by
        have h1_ : ((a.2.2.val + b.2.2.val + a.1.val * b.2.1.val) % 5 + s * ((a.1.val + b.1.val) % 5)) % 5 =
            (a.2.2.val + b.2.2.val + a.1.val * b.2.1.val + s * (a.1.val + b.1.val)) % 5 := by
          rw [Nat.add_mod (_ % 5), Nat.mod_mod, mod5_mul_right, ← Nat.add_mod]
        rw [Nat.add_mod (_ + _), h1_, hquad a.1.val b.1.val a.1.isLt b.1.isLt, ← Nat.add_mod]
      have hR : ((a.2.2.val + s * a.1.val + 3 * k * a.1.val * a.1.val) % 5 +
          (b.2.2.val + s * b.1.val + 3 * k * b.1.val * b.1.val) % 5 +
          a.1.val * ((b.2.1.val + k * b.1.val) % 5)) % 5 =
          (a.2.2.val + s * a.1.val + 3 * k * a.1.val * a.1.val +
           (b.2.2.val + s * b.1.val + 3 * k * b.1.val * b.1.val) +
           a.1.val * (b.2.1.val + k * b.1.val)) % 5 := by
        rw [Nat.add_mod ((a.2.2.val + s * a.1.val + 3 * k * a.1.val * a.1.val) % 5 + (b.2.2.val + s * b.1.val + 3 * k * b.1.val * b.1.val) % 5) (a.1.val * ((b.2.1.val + k * b.1.val) % 5)) 5,
            mod5_add_both (a.2.2.val + s * a.1.val + 3 * k * a.1.val * a.1.val) (b.2.2.val + s * b.1.val + 3 * k * b.1.val * b.1.val),
            mod5_mul_right a.1.val (b.2.1.val + k * b.1.val),
            ← Nat.add_mod (a.2.2.val + s * a.1.val + 3 * k * a.1.val * a.1.val + (b.2.2.val + s * b.1.val + 3 * k * b.1.val * b.1.val)) (a.1.val * (b.2.1.val + k * b.1.val)) 5]
      rw [hL, hR, Nat.mul_add, Nat.mul_add]; congr 1; omega
  exact heis5_auto_preserves A hA (heis5Psi k s) (heis5Psi ki si) hinv1 hinv2 hmul

/-! ### Part 8: Case 1 (160-Pair Refutation) + Case 2 (Empty-Column Kill-Shot) → Master Crown `25`! -/

private theorem heis5KillMask_sound (A : Heis5 → Bool) (hA : Prog3APFree heis5Group (fun p => A p = true))
    (x0 x1 : Fin 5) (hne : x0 ≠ x1) (k : Nat) (hk : k < 25) :
    let m0 := maskF52 (fun y z => A (x0, y, z))
    let m1 := maskF52 (fun y z => A (x1, y, z))
    let x2 : Fin 5 := ⟨(2 * x1.val + 5 - x0.val) % 5, Nat.mod_lt _ (by decide)⟩
    (heis5KillMask x0.val m0 x1.val m1).testBit k = true →
    A (x2, ⟨k / 5, by omega⟩, ⟨k % 5, Nat.mod_lt _ (by decide)⟩) = false := by
  intro m0 m1 x2 hbit
  unfold heis5KillMask at hbit
  have hgen : ∀ (L0 : List Nat) (acc : Nat), (∀ i ∈ L0, i < 25) →
      (L0.foldl (fun acc i0 =>
        if !m0.testBit i0 then acc
        else
          let y0 := i0 / 5; let z0 := i0 % 5
          (List.range 25).foldl (fun acc2 i1 =>
            if !m1.testBit i1 then acc2
            else
              let y1 := i1 / 5; let z1 := i1 % 5
              let y2 := (2 * y1 + 5 - y0) % 5
              let z2 := (2 * z1 + 5 - z0 + ((x1.val + 5 - x0.val) % 5) * (y1 + 5 - y0)) % 5
              acc2 ||| (1 <<< (5 * y2 + z2))) acc) acc).testBit k = true →
      acc.testBit k = true ∨ ∃ i0 < 25, ∃ i1 < 25, m0.testBit i0 = true ∧ m1.testBit i1 = true ∧
        5 * ((2 * (i1 / 5) + 5 - i0 / 5) % 5) + ((2 * (i1 % 5) + 5 - i0 % 5 + ((x1.val + 5 - x0.val) % 5) * (i1 / 5 + 5 - i0 / 5)) % 5) = k := by
    intro L0; induction L0 with
    | nil => intro acc _ h; exact Or.inl h
    | cons i0 rest ih0 =>
      intro acc hL0 h; simp only [List.foldl_cons] at h
      rcases ih0 _ (fun x hx => hL0 x (List.mem_cons_of_mem i0 hx)) h with ha | hex
      · cases hm0 : m0.testBit i0 with
        | false => simp only [hm0, Bool.not_false, ↓reduceIte] at ha; exact Or.inl ha
        | true =>
          simp only [hm0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ha
          have hin : ∀ (L1 : List Nat) (acc2 : Nat), (∀ j ∈ L1, j < 25) →
              (L1.foldl (fun acc2 i1 =>
                if !m1.testBit i1 then acc2
                else
                  let y1 := i1 / 5; let z1 := i1 % 5
                  let y2 := (2 * y1 + 5 - i0 / 5) % 5
                  let z2 := (2 * z1 + 5 - i0 % 5 + ((x1.val + 5 - x0.val) % 5) * (y1 + 5 - i0 / 5)) % 5
                  acc2 ||| (1 <<< (5 * y2 + z2))) acc2).testBit k = true →
              acc2.testBit k = true ∨ ∃ i1 < 25, m1.testBit i1 = true ∧
                5 * ((2 * (i1 / 5) + 5 - i0 / 5) % 5) + ((2 * (i1 % 5) + 5 - i0 % 5 + ((x1.val + 5 - x0.val) % 5) * (i1 / 5 + 5 - i0 / 5)) % 5) = k := by
            intro L1; induction L1 with
            | nil => intro a2 _ h'; exact Or.inl h'
            | cons i1 r1 ih1 =>
              intro a2 hL1 h'; simp only [List.foldl_cons] at h'
              rcases ih1 _ (fun x hx => hL1 x (List.mem_cons_of_mem i1 hx)) h' with ha2 | hex1
              · cases hm1 : m1.testBit i1 with
                | false => simp only [hm1, Bool.not_false, ↓reduceIte] at ha2; exact Or.inl ha2
                | true =>
                  simp only [hm1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, testBit_1_shl, decide_eq_true_eq] at ha2
                  rcases ha2 with h_a | h_b
                  · exact Or.inl h_a
                  · exact Or.inr ⟨i1, hL1 i1 (List.mem_cons_self ..), hm1, h_b.symm⟩
              · exact Or.inr hex1
          rcases hin (List.range 25) acc (fun j hj => List.mem_range.mp hj) ha with ha' | ⟨i1, hi1, hm1, heq⟩
          · exact Or.inl ha'
          · exact Or.inr ⟨i0, hL0 i0 (List.mem_cons_self ..), i1, hi1, hm0, hm1, heq⟩
      · exact Or.inr hex
  rcases hgen (List.range 25) 0 (fun i hi => List.mem_range.mp hi) hbit with h0 | ⟨i0, hi0, i1, hi1, hm0, hm1, heq⟩
  · simp at h0
  · have hA0 : A (x0, ⟨i0 / 5, by omega⟩, ⟨i0 % 5, Nat.mod_lt _ (by decide)⟩) = true := by
      have htb := maskF52_testBit (fun y z => A (x0, y, z)) ⟨i0 / 5, by omega⟩ ⟨i0 % 5, Nat.mod_lt _ (by decide)⟩
      dsimp only at htb; rw [Nat.div_add_mod i0 5] at htb; rwa [htb] at hm0
    have hA1 : A (x1, ⟨i1 / 5, by omega⟩, ⟨i1 % 5, Nat.mod_lt _ (by decide)⟩) = true := by
      have htb := maskF52_testBit (fun y z => A (x1, y, z)) ⟨i1 / 5, by omega⟩ ⟨i1 % 5, Nat.mod_lt _ (by decide)⟩
      dsimp only at htb; rw [Nat.div_add_mod i1 5] at htb; rwa [htb] at hm1
    cases hA2 : A (x2, ⟨k / 5, by omega⟩, ⟨k % 5, Nat.mod_lt _ (by decide)⟩) with
    | false => rfl
    | true =>
      exfalso
      let a : Fin 5 := ⟨(x1.val + 5 - x0.val) % 5, Nat.mod_lt _ (by decide)⟩
      let b : Fin 5 := ⟨(i1 / 5 + 5 - i0 / 5) % 5, Nat.mod_lt _ (by decide)⟩
      let c : Fin 5 := ⟨(i1 % 5 + 5 - i0 % 5 + 25 - x0.val * b.val) % 5, Nat.mod_lt _ (by decide)⟩
      let g : Heis5 := (x0, ⟨i0 / 5, by omega⟩, ⟨i0 % 5, Nat.mod_lt _ (by decide)⟩)
      let h : Heis5 := (a, b, c)
      have hhh : heis5Group.mul h h ≠ heis5Group.one := by
        intro h1; have hx := congrArg (fun p => p.1.val) h1
        dsimp only [heis5Group, h, a] at hx; apply hne; apply Fin.ext; have := x0.isLt; have := x1.isLt; omega
      have hxb : x0.val * b.val ≤ 25 := Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt x0.isLt) (Nat.le_of_lt b.isLt)) (by decide)
      have hgh : heis5Group.mul g h = (x1, ⟨i1 / 5, by omega⟩, ⟨i1 % 5, Nat.mod_lt _ (by decide)⟩) := by
        apply Prod.ext
        · apply Fin.ext; dsimp only [heis5Group, g, h, a]; have := x0.isLt; have := x1.isLt; omega
        · apply Prod.ext
          · apply Fin.ext; dsimp only [heis5Group, g, h, b]; omega
          · apply Fin.ext; dsimp only [heis5Group, g, h, c]; omega
      have hgh2 : heis5Group.mul (heis5Group.mul g h) h = (x2, ⟨k / 5, by omega⟩, ⟨k % 5, Nat.mod_lt _ (by decide)⟩) := by
        rw [hgh]; apply Prod.ext
        · apply Fin.ext; dsimp only [heis5Group, h, a, x2]; have := x0.isLt; have := x1.isLt; omega
        · apply Prod.ext
          · apply Fin.ext; dsimp only [heis5Group, h, b]
            have hky : k / 5 = (2 * (i1 / 5) + 5 - i0 / 5) % 5 := by
              have := Nat.mod_lt (2 * (i1 % 5) + 5 - i0 % 5 + (x1.val + 5 - x0.val) % 5 * (i1 / 5 + 5 - i0 / 5)) (by decide : 0 < 5); omega
            rw [hky]; omega
          · apply Fin.ext; dsimp only [heis5Group, h, c, a, b]
            have hkz : k % 5 = (2 * (i1 % 5) + 5 - i0 % 5 + (x1.val + 5 - x0.val) % 5 * (i1 / 5 + 5 - i0 / 5)) % 5 := by
              have := Nat.mod_lt (2 * (i1 % 5) + 5 - i0 % 5 + (x1.val + 5 - x0.val) % 5 * (i1 / 5 + 5 - i0 / 5)) (by decide : 0 < 5); omega
            rw [hkz]
            have hmod : (i1 % 5 + (i1 % 5 + 5 - i0 % 5 + 25 - x0.val * ((i1 / 5 + 5 - i0 / 5) % 5)) % 5 +
                x1.val * ((i1 / 5 + 5 - i0 / 5) % 5)) % 5 =
                (2 * (i1 % 5) + 5 - i0 % 5 + (x1.val + 5 - x0.val) % 5 * (i1 / 5 + 5 - i0 / 5)) % 5 := by
              have hx1b : (x1.val * ((i1 / 5 + 5 - i0 / 5) % 5)) % 5 =
                  (x0.val * ((i1 / 5 + 5 - i0 / 5) % 5) + (x1.val + 5 - x0.val) % 5 * (i1 / 5 + 5 - i0 / 5)) % 5 := by
                have h2m : ((x1.val + 5 - x0.val) % 5 * (i1 / 5 + 5 - i0 / 5)) % 5 =
                    ((x1.val + 5 - x0.val) * ((i1 / 5 + 5 - i0 / 5) % 5)) % 5 := by
                  rw [mod5_mul_left, mod5_mul_right]
                rw [Nat.add_mod (x0.val * _), h2m, ← Nat.add_mod, ← Nat.add_mul]
                have hx1' : (x0.val + (x1.val + 5 - x0.val)) % 5 = x1.val % 5 := by have := x0.isLt; have := x1.isLt; omega
                rw [Nat.mul_mod (x0.val + _), hx1', ← Nat.mul_mod]
              have h1_ : (i1 % 5 + (i1 % 5 + 5 - i0 % 5 + 25 - x0.val * ((i1 / 5 + 5 - i0 / 5) % 5)) % 5 +
                  x1.val * ((i1 / 5 + 5 - i0 / 5) % 5)) % 5 =
                  (i1 % 5 + (i1 % 5 + 5 - i0 % 5 + 25 - x0.val * ((i1 / 5 + 5 - i0 / 5) % 5)) +
                   (x0.val * ((i1 / 5 + 5 - i0 / 5) % 5) + (x1.val + 5 - x0.val) % 5 * (i1 / 5 + 5 - i0 / 5))) % 5 := by
                rw [Nat.add_mod (i1 % 5 + (i1 % 5 + 5 - i0 % 5 + 25 - x0.val * ((i1 / 5 + 5 - i0 / 5) % 5)) % 5) (x1.val * ((i1 / 5 + 5 - i0 / 5) % 5)) 5,
                    mod5_add_right (i1 % 5) (i1 % 5 + 5 - i0 % 5 + 25 - x0.val * ((i1 / 5 + 5 - i0 / 5) % 5)),
                    hx1b,
                    ← Nat.add_mod (i1 % 5 + (i1 % 5 + 5 - i0 % 5 + 25 - x0.val * ((i1 / 5 + 5 - i0 / 5) % 5))) (x0.val * ((i1 / 5 + 5 - i0 / 5) % 5) + (x1.val + 5 - x0.val) % 5 * (i1 / 5 + 5 - i0 / 5)) 5]
              rw [h1_]
              have hsub : i1 % 5 + (i1 % 5 + 5 - i0 % 5 + 25 - x0.val * ((i1 / 5 + 5 - i0 / 5) % 5)) +
                  (x0.val * ((i1 / 5 + 5 - i0 / 5) % 5) + (x1.val + 5 - x0.val) % 5 * (i1 / 5 + 5 - i0 / 5)) =
                  (2 * (i1 % 5) + 5 - i0 % 5 + (x1.val + 5 - x0.val) % 5 * (i1 / 5 + 5 - i0 / 5)) + 5 * 5 := by
                have hxb' : x0.val * ((i1 / 5 + 5 - i0 / 5) % 5) ≤ 25 := hxb
                omega
              rw [hsub, Nat.add_mul_mod_self_right]
            exact hmod
      exact hA g h hhh hA0 (by rw [hgh]; exact hA1) (by rw [hgh2]; exact hA2)

private theorem heis5KillMid01_sound (A : Heis5 → Bool) (hA : Prog3APFree heis5Group (fun p => A p = true))
    (k : Nat) (hk : k < 25) :
    let m0 := maskF52 (fun y z => A (⟨0, by decide⟩, y, z))
    let m1 := maskF52 (fun y z => A (⟨1, by decide⟩, y, z))
    (heis5KillMid01 m0 m1).testBit k = true →
    A (⟨3, by decide⟩, ⟨k / 5, by omega⟩, ⟨k % 5, Nat.mod_lt _ (by decide)⟩) = false := by
  intro m0 m1 hbit
  unfold heis5KillMid01 at hbit
  have hgen : ∀ (L0 : List Nat) (acc : Nat), (∀ i ∈ L0, i < 25) →
      (L0.foldl (fun acc i0 =>
        if !m0.testBit i0 then acc
        else
          let y0 := i0 / 5; let z0 := i0 % 5
          (List.range 25).foldl (fun acc2 i1 =>
            if !m1.testBit i1 then acc2
            else
              let y1 := i1 / 5; let z1 := i1 % 5
              let y3 := (3 * (y0 + y1)) % 5
              let z3 := (3 * (z0 + z1) + 3 * (y1 + 5 - y0)) % 5
              acc2 ||| (1 <<< (5 * y3 + z3))) acc) acc).testBit k = true →
      acc.testBit k = true ∨ ∃ i0 < 25, ∃ i1 < 25, m0.testBit i0 = true ∧ m1.testBit i1 = true ∧
        5 * ((3 * (i0 / 5 + i1 / 5)) % 5) + ((3 * (i0 % 5 + i1 % 5) + 3 * (i1 / 5 + 5 - i0 / 5)) % 5) = k := by
    intro L0; induction L0 with
    | nil => intro acc _ h; exact Or.inl h
    | cons i0 rest ih0 =>
      intro acc hL0 h; simp only [List.foldl_cons] at h
      rcases ih0 _ (fun x hx => hL0 x (List.mem_cons_of_mem i0 hx)) h with ha | hex
      · cases hm0 : m0.testBit i0 with
        | false => simp only [hm0, Bool.not_false, ↓reduceIte] at ha; exact Or.inl ha
        | true =>
          simp only [hm0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ha
          have hin : ∀ (L1 : List Nat) (acc2 : Nat), (∀ j ∈ L1, j < 25) →
              (L1.foldl (fun acc2 i1 =>
                if !m1.testBit i1 then acc2
                else
                  let y1 := i1 / 5; let z1 := i1 % 5
                  let y3 := (3 * (i0 / 5 + y1)) % 5
                  let z3 := (3 * (i0 % 5 + z1) + 3 * (y1 + 5 - i0 / 5)) % 5
                  acc2 ||| (1 <<< (5 * y3 + z3))) acc2).testBit k = true →
              acc2.testBit k = true ∨ ∃ i1 < 25, m1.testBit i1 = true ∧
                5 * ((3 * (i0 / 5 + i1 / 5)) % 5) + ((3 * (i0 % 5 + i1 % 5) + 3 * (i1 / 5 + 5 - i0 / 5)) % 5) = k := by
            intro L1; induction L1 with
            | nil => intro a2 _ h'; exact Or.inl h'
            | cons i1 r1 ih1 =>
              intro a2 hL1 h'; simp only [List.foldl_cons] at h'
              rcases ih1 _ (fun x hx => hL1 x (List.mem_cons_of_mem i1 hx)) h' with ha2 | hex1
              · cases hm1 : m1.testBit i1 with
                | false => simp only [hm1, Bool.not_false, ↓reduceIte] at ha2; exact Or.inl ha2
                | true =>
                  simp only [hm1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, testBit_1_shl, decide_eq_true_eq] at ha2
                  rcases ha2 with h_a | h_b
                  · exact Or.inl h_a
                  · exact Or.inr ⟨i1, hL1 i1 (List.mem_cons_self ..), hm1, h_b.symm⟩
              · exact Or.inr hex1
          rcases hin (List.range 25) acc (fun j hj => List.mem_range.mp hj) ha with ha' | ⟨i1, hi1, hm1, heq⟩
          · exact Or.inl ha'
          · exact Or.inr ⟨i0, hL0 i0 (List.mem_cons_self ..), i1, hi1, hm0, hm1, heq⟩
      · exact Or.inr hex
  rcases hgen (List.range 25) 0 (fun i hi => List.mem_range.mp hi) hbit with h0 | ⟨i0, hi0, i1, hi1, hm0, hm1, heq⟩
  · simp at h0
  · have hA0 : A (⟨0, by decide⟩, ⟨i0 / 5, by omega⟩, ⟨i0 % 5, Nat.mod_lt _ (by decide)⟩) = true := by
      have htb := maskF52_testBit (fun y z => A (⟨0, by decide⟩, y, z)) ⟨i0 / 5, by omega⟩ ⟨i0 % 5, Nat.mod_lt _ (by decide)⟩
      dsimp only at htb; rw [Nat.div_add_mod i0 5] at htb; rwa [htb] at hm0
    have hA1 : A (⟨1, by decide⟩, ⟨i1 / 5, by omega⟩, ⟨i1 % 5, Nat.mod_lt _ (by decide)⟩) = true := by
      have htb := maskF52_testBit (fun y z => A (⟨1, by decide⟩, y, z)) ⟨i1 / 5, by omega⟩ ⟨i1 % 5, Nat.mod_lt _ (by decide)⟩
      dsimp only at htb; rw [Nat.div_add_mod i1 5] at htb; rwa [htb] at hm1
    cases hA3 : A (⟨3, by decide⟩, ⟨k / 5, by omega⟩, ⟨k % 5, Nat.mod_lt _ (by decide)⟩) with
    | false => rfl
    | true =>
      exfalso
      let b : Fin 5 := ⟨(3 * (i1 / 5 + 5 - i0 / 5)) % 5, Nat.mod_lt _ (by decide)⟩
      let c : Fin 5 := ⟨(k % 5 + 5 - i0 % 5) % 5, Nat.mod_lt _ (by decide)⟩
      let g : Heis5 := (⟨0, by decide⟩, ⟨i0 / 5, by omega⟩, ⟨i0 % 5, Nat.mod_lt _ (by decide)⟩)
      let h : Heis5 := (⟨3, by decide⟩, b, c)
      have hhh : heis5Group.mul h h ≠ heis5Group.one := by
        intro h1; have hx := congrArg (fun p => p.1.val) h1; dsimp only [heis5Group, h] at hx; omega
      have hky : k / 5 = (3 * (i0 / 5 + i1 / 5)) % 5 := by
        have := Nat.mod_lt (3 * (i0 % 5 + i1 % 5) + 3 * (i1 / 5 + 5 - i0 / 5)) (by decide : 0 < 5); omega
      have hkz : k % 5 = (3 * (i0 % 5 + i1 % 5) + 3 * (i1 / 5 + 5 - i0 / 5)) % 5 := by
        have := Nat.mod_lt (3 * (i0 % 5 + i1 % 5) + 3 * (i1 / 5 + 5 - i0 / 5)) (by decide : 0 < 5); omega
      have hgh : heis5Group.mul g h = (⟨3, by decide⟩, ⟨k / 5, by omega⟩, ⟨k % 5, Nat.mod_lt _ (by decide)⟩) := by
        apply Prod.ext; rfl; apply Prod.ext
        · apply Fin.ext; dsimp only [heis5Group, g, h, b]; rw [hky]; omega
        · apply Fin.ext; dsimp only [heis5Group, g, h, c]; omega
      have hgh2 : heis5Group.mul (heis5Group.mul g h) h = (⟨1, by decide⟩, ⟨i1 / 5, by omega⟩, ⟨i1 % 5, Nat.mod_lt _ (by decide)⟩) := by
        rw [hgh]; apply Prod.ext
        · apply Fin.ext; dsimp only [heis5Group, h]
        · apply Prod.ext
          · apply Fin.ext; dsimp only [heis5Group, h, b]; rw [hky]; omega
          · apply Fin.ext; dsimp only [heis5Group, h, c, b]; rw [hkz]; omega
      exact hA g h hhh hA0 (by rw [hgh]; exact hA3) (by rw [hgh2]; exact hA1)

private theorem checkSubsetsC2_sound (m0 m1 s3 s4 : Nat) :
    ∀ (vs : List Nat) (c2 k2 target : Nat),
      checkSubsetsC2 m0 m1 s3 s4 vs c2 k2 = true →
      vs.Nodup → (∀ v ∈ vs, v < 25 ∧ c2.testBit v = false) →
      target < 2 ^ 25 → c2 < 2 ^ 25 → k2 = popN 25 c2 →
      (∀ i < 25, c2.testBit i = true → target.testBit i = true) →
      (∀ i < 25, target.testBit i = true → c2.testBit i = true ∨ i ∈ vs) →
      2 ≤ popN 25 target → popN 25 target ≤ 6 →
      12 + popN 25 target +
        popN 25 (s3 &&& (all25Mask ^^^ (heis5KillMask 2 target 0 m0 ||| heis5KillMask 1 m1 2 target))) +
        popN 25 (s4 &&& (all25Mask ^^^ heis5KillMask 0 m0 2 target)) ≤ 25 := by
  intro vs; induction vs with
  | nil =>
    intro c2 k2 target hchk _ _ ht_lt hc_lt hk2 hsub hcov hge2 hle6
    have heq : c2 = target := by
      apply Nat.eq_of_testBit_eq; intro i
      by_cases hi : i < 25
      · cases hci : c2.testBit i with
        | true => exact (hsub i hi hci).symm
        | false =>
          cases hti : target.testBit i with
          | false => rfl
          | true => rcases hcov i hi hti with h | h; rw [hci] at h; cases h; cases h
      · have hpow : 2 ^ 25 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc_lt hpow),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ht_lt hpow)]
    subst heq; unfold checkSubsetsC2 at hchk
    have hnf : (k2 < 2 || k2 > 6) = false := by
      cases hb : (k2 < 2 || k2 > 6)
      · rfl
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at hb; omega
    simp only [hnf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
    rw [← hk2]; exact hchk
  | cons v vs ih =>
    intro c2 k2 target hchk hnd hvs ht_lt hc_lt hk2 hsub hcov hge2 hle6
    unfold checkSubsetsC2 at hchk; rw [Bool.and_eq_true] at hchk
    have hv25 : v < 25 := (hvs v (List.mem_cons_self ..)).1
    have hcv : c2.testBit v = false := (hvs v (List.mem_cons_self ..)).2
    have hnd' := List.nodup_cons.mp hnd
    have hvs' : ∀ u ∈ vs, u < 25 ∧ c2.testBit u = false := fun u hu => hvs u (List.mem_cons_of_mem v hu)
    cases htv : target.testBit v with
    | false =>
      exact ih c2 k2 target hchk.1 hnd'.2 hvs' ht_lt hc_lt hk2 hsub (fun i hi hti => by
        rcases hcov i hi hti with h | h
        · exact Or.inl h
        · rcases List.mem_cons.mp h with rfl | hm; rw [htv] at hti; cases hti; exact Or.inr hm) hge2 hle6
    | true =>
      let c2' := c2 ||| (1 <<< v)
      have hc'_lt : c2' < 2 ^ 25 := Nat.or_lt_two_pow hc_lt (by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hv25)
      have hpop' : k2 + 1 = popN 25 c2' := by
        rw [hk2]
        have hadd : ∀ k, popN k c2' = popN k c2 + if v < k then 1 else 0 := by
          intro k; induction k with | zero => simp [popN] | succ k ihk =>
            simp only [popN]; dsimp only [c2'] at ihk ⊢; rw [Nat.testBit_or, testBit_1_shl]
            by_cases hvk : k = v
            · subst hvk
              simp only [Nat.lt_irrefl, ↓reduceIte, Nat.add_zero] at ihk
              simp only [decide_true, Bool.or_true, ↓reduceIte, Nat.lt_succ_self, hcv, Bool.false_eq_true]
              omega
            · have hbf : decide (k = v) = false := decide_eq_false hvk
              rw [hbf, Bool.or_false]
              by_cases hlt : v < k
              · have hlt2 : v < k + 1 := by omega
                simp only [hlt, hlt2, ↓reduceIte] at ihk ⊢
                cases c2.testBit k <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
              · have hlt2 : ¬ (v < k + 1) := by omega
                simp only [hlt, hlt2, ↓reduceIte] at ihk ⊢
                cases c2.testBit k <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
        have h25 := hadd 25; simp only [hv25, ↓reduceIte] at h25; omega
      have hsub' : ∀ i < 25, c2'.testBit i = true → target.testBit i = true := by
        intro i hi hbi; dsimp only [c2'] at hbi; rw [Nat.testBit_or, Bool.or_eq_true, testBit_1_shl, decide_eq_true_eq] at hbi
        rcases hbi with h | rfl; exact hsub i hi h; exact htv
      have hk2_lt6 : ¬ (k2 ≥ 6) := by
        have hle_t : popN 25 c2' ≤ popN 25 target := popN_le_of_bits 25 c2' target hsub'
        omega
      have h2 := hchk.2; simp only [hk2_lt6, ↓reduceIte] at h2
      exact ih c2' (k2 + 1) target h2 hnd'.2
        (fun u hu => ⟨(hvs' u hu).1, by dsimp only [c2']; rw [Nat.testBit_or, (hvs' u hu).2, testBit_1_shl]; have hne : u ≠ v := fun h => hnd'.1 (h ▸ hu); simp [hne]⟩)
        ht_lt hc'_lt hpop' hsub'
        (fun i hi hti => by
          rcases hcov i hi hti with h | h
          · left; dsimp only [c2']; rw [Nat.testBit_or, h, Bool.true_or]
          · rcases List.mem_cons.mp h with rfl | hm
            · left; dsimp only [c2']; rw [Nat.testBit_or, testBit_1_shl]; simp
            · exact Or.inr hm) hge2 hle6

private theorem f52Reps0_pop6_chk : f52Reps0.all (fun m => popN 25 m == 6) = true := by decide +kernel
private theorem f52Reps1_pop6_chk : f52Reps1.all (fun m => popN 25 m == 6) = true := by decide +kernel

private theorem heis5Psi_shift_c1 (B : Heis5 → Bool) (sy sz_ : Nat) (hsy : sy < 5) (hsz_ : sz_ < 5) :
    let kp := (5 - sy) % 5
    let sp := (5 - sz_ + 2 * kp) % 5
    maskF52 (fun y z => B (heis5Psi kp sp (⟨1, by decide⟩, y, z))) =
      f52Shift (maskF52 (fun y z => B (⟨1, by decide⟩, y, z))) sy sz_ := by
  intro kp sp
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 25
  · have h5 : 5 * (k / 5) + k % 5 = k := Nat.div_add_mod k 5
    have htbC := maskF52_testBit (fun y z => B (heis5Psi kp sp (⟨1, by decide⟩, y, z))) ⟨k / 5, by omega⟩ ⟨k % 5, Nat.mod_lt _ (by decide)⟩
    dsimp only at htbC; rw [h5] at htbC; rw [htbC]
    apply Bool.eq_iff_iff.mpr; rw [f52Shift_testBit]
    let yb : Fin 5 := ⟨(k / 5 + kp) % 5, Nat.mod_lt _ (by decide)⟩
    let zb : Fin 5 := ⟨(k % 5 + sp + 3 * kp) % 5, Nat.mod_lt _ (by decide)⟩
    have hCval : B (heis5Psi kp sp (⟨1, by decide⟩, ⟨k / 5, by omega⟩, ⟨k % 5, Nat.mod_lt _ (by decide)⟩)) = B (⟨1, by decide⟩, yb, zb) := by
      dsimp only [heis5Psi, yb, zb]; congr 1; apply Prod.ext; rfl; apply Prod.ext <;> (apply Fin.ext; simp)
    rw [hCval]; constructor
    · intro hB1
      let idx := 5 * yb.val + zb.val
      have hidx : idx < 25 := by have := yb.isLt; have := zb.isLt; omega
      refine ⟨idx, hidx, by dsimp only [idx]; rw [maskF52_testBit (fun y z => B (⟨1, by decide⟩, y, z)) yb zb]; exact hB1, ?_⟩
      have hi1 : idx / 5 = yb.val := by dsimp only [idx]; have := zb.isLt; omega
      have hi2 : idx % 5 = zb.val := by dsimp only [idx]; have := zb.isLt; omega
      rw [hi1, hi2]; dsimp only [yb, zb, kp, sp]; omega
    · rintro ⟨i, hi, hmi, heq⟩
      have h5i : 5 * (i / 5) + i % 5 = i := Nat.div_add_mod i 5
      have htbB := maskF52_testBit (fun y z => B (⟨1, by decide⟩, y, z)) ⟨i / 5, by omega⟩ ⟨i % 5, Nat.mod_lt _ (by decide)⟩
      dsimp only at htbB; rw [h5i] at htbB; rw [htbB] at hmi
      have hy_eq : (⟨i / 5, by omega⟩ : Fin 5) = yb := by apply Fin.ext; dsimp only [yb, kp]; have := Nat.mod_lt (i % 5 + sz_) (by decide : 0 < 5); omega
      have hz_eq : (⟨i % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = zb := by apply Fin.ext; dsimp only [zb, kp, sp]; have := Nat.mod_lt (i % 5 + sz_) (by decide : 0 < 5); omega
      rwa [hy_eq, hz_eq] at hmi
  · have hpow : 2 ^ 25 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (maskF52_lt _) hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (f52Shift_lt ..) hpow)]

private theorem fin5_excl_ge5 (f : Fin 5 → Nat) (c : Fin 5)
    (h6 : ∀ x : Fin 5, f x ≤ 6)
    (hno2 : ∀ x1 x2 : Fin 5, x1 ≠ x2 → ¬ (f x1 = 6 ∧ f x2 = 6))
    (hsum : ((List.finRange 5).map f).sum = 26) : 5 ≤ f c := by
  have hfin5 : List.finRange 5 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩] := by decide
  rw [hfin5] at hsum
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsum
  have := h6 ⟨0, by decide⟩; have := h6 ⟨1, by decide⟩; have := h6 ⟨2, by decide⟩
  have := h6 ⟨3, by decide⟩; have := h6 ⟨4, by decide⟩
  have := hno2 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide); have := hno2 ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
  have := hno2 ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide); have := hno2 ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide)
  have := hno2 ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide); have := hno2 ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
  have := hno2 ⟨1, by decide⟩ ⟨4, by decide⟩ (by decide); have := hno2 ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide)
  have := hno2 ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide); have := hno2 ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide)
  rcases c with ⟨cv, hcv⟩
  have hc : cv = 0 ∨ cv = 1 ∨ cv = 2 ∨ cv = 3 ∨ cv = 4 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> omega

private theorem heis5_case1_C0_C1_le_25 (A : Heis5 → Bool) (hA : Prog3APFree heis5Group (fun p => A p = true))
    (hc0 : countF52 (fun y z => A (⟨0, by decide⟩, y, z)) = 6)
    (hc1 : countF52 (fun y z => A (⟨1, by decide⟩, y, z)) = 6) :
    countHeis5 A ≤ 25 := by
  -- Step 1: Apply `G0` (`L_{(0, y0', z0')}` + `heis5G0Auto`) to move `C_0` into `f52Reps0` while preserving `|C_1| = 6`!
  have hg0_in := ((f52_capset_master _ (heis5_coset_is3APFree A hA ⟨0, by decide⟩)).2 hc0).2.2
  unfold f52G0InReps0 at hg0_in
  simp only [List.any_eq_true, List.mem_range, List.contains_eq_mem, decide_eq_true_eq] at hg0_in
  rcases hg0_in with ⟨v, hv, t, ht, y0, hy0, z0, hz0, hmemR0⟩
  -- Let `B(x, y, z) := A(x, v⁻¹*(y - y0), ...)` so `mask(B ∩ C_0) = f52ApplyG0 (mask(A ∩ C_0)) v t y0 z0 ∈ f52Reps0`!
  let vi := inv5 v
  have hv_c : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by simpa using hv
  have hvi_mem : vi ∈ ([1, 2, 3, 4] : List Nat) := by rcases hv_c with rfl | rfl | rfl | rfl <;> decide
  let ti := (vi * ((5 - t) * vi % 5)) % 5
  have hti_lt : ti < 5 := Nat.mod_lt _ (by decide)
  -- First apply left-shift by `(0, (5-y0)%5, (5-z0)%5)` to `B1`, wait:
  -- For `B1(p) = A (heis5G0Auto vi ti (heis5Group.mul (0, (5-y0)%5, (5-z0)%5) p))`:
  -- Wait: if `p = (0, y', z')`, then `q = (0, y'-y0, z'-z0)`, and `heis5G0Auto vi ti q` is the exact inverse of `heis5G0Auto v t + (y0, z0)`!
  let A1 : Heis5 → Bool := fun p => A (heis5G0Auto vi ti p)
  have ⟨hcnt1, hfree1⟩ := heis5G0Auto_preserves vi ti hvi_mem hti_lt A hA
  let gShift : Heis5 := (⟨0, by decide⟩, ⟨(5 - y0) % 5, Nat.mod_lt _ (by decide)⟩, ⟨(5 - z0) % 5, Nat.mod_lt _ (by decide)⟩)
  let B : Heis5 → Bool := fun p => A1 (heis5Group.mul gShift p)
  have ⟨hcntB, hfreeB⟩ := heis5_left_shift_preserves A1 hfree1 gShift
  have hB_cnt : countHeis5 B = countHeis5 A := by rw [hcntB, hcnt1]
  have hB_c0 : maskF52 (fun y z => B (⟨0, by decide⟩, y, z)) = f52ApplyG0 (maskF52 (fun y z => A (⟨0, by decide⟩, y, z))) v t y0 z0 := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 25
    · have h5 : 5 * (k / 5) + k % 5 = k := Nat.div_add_mod k 5
      have htbB := maskF52_testBit (fun y z => B (⟨0, by decide⟩, y, z)) ⟨k / 5, by omega⟩ ⟨k % 5, Nat.mod_lt _ (by decide)⟩
      dsimp only at htbB; rw [h5] at htbB; rw [htbB]
      -- Compute inverse point `(ya, za)`
      let ya : Fin 5 := ⟨(vi * ((k / 5 + (5 - y0) % 5) % 5)) % 5, Nat.mod_lt _ (by decide)⟩
      let za : Fin 5 := ⟨(vi * ((k % 5 + (5 - z0) % 5) % 5) + ti * ((k / 5 + (5 - y0) % 5) % 5)) % 5, Nat.mod_lt _ (by decide)⟩
      have hBval : B (⟨0, by decide⟩, ⟨k / 5, by omega⟩, ⟨k % 5, Nat.mod_lt _ (by decide)⟩) = A (⟨0, by decide⟩, ya, za) := by
        dsimp only [B, A1, heis5G0Auto, heis5Group, gShift, ya, za]
        congr 1; apply Prod.ext; rfl; apply Prod.ext
        · apply Fin.ext; dsimp only; rw [Nat.add_comm ((5 - y0) % 5)]
        · apply Fin.ext; dsimp only; simp only [Nat.zero_mul, Nat.add_zero]; rw [Nat.add_comm ((5 - z0) % 5), Nat.add_comm ((5 - y0) % 5)]
      rw [hBval]
      have hfwd_inv : ∀ y' z' : Nat, y' < 5 → z' < 5 →
          (((v * y' + y0) % 5 = k / 5 ∧ (v * z' + t * y' + z0) % 5 = k % 5) ↔ (y' = ya.val ∧ z' = za.val)) := by
        intro y' z' hy' hz'
        have hlin := fun a b (ha : a < 5) (hb : b < 5) =>
          List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp heis5G0_lin_inv_check
            v hv) t (List.mem_range.mpr ht)) a (List.mem_range.mpr ha)) b (List.mem_range.mpr hb)
        constructor
        · rintro ⟨hyk, hzk⟩
          have h1 := hlin y' z' hy' hz'
          simp only [Bool.and_eq_true, beq_iff_eq] at h1
          have hdy : (k / 5 + (5 - y0) % 5) % 5 = (v * y') % 5 := by rw [← hyk]; omega
          have hdz : (k % 5 + (5 - z0) % 5) % 5 = (v * z' + t * y') % 5 := by rw [← hzk]; omega
          dsimp only [ya, za]; rw [hdy, hdz]; exact ⟨h1.1.1.1.symm, h1.1.1.2.symm⟩
        · rintro ⟨hy_eq, hz_eq⟩
          rw [hy_eq, hz_eq]
          have h1 := hlin ((k / 5 + (5 - y0) % 5) % 5) ((k % 5 + (5 - z0) % 5) % 5) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
          simp only [Bool.and_eq_true, beq_iff_eq] at h1
          dsimp only [ya, za]
          constructor
          · rw [Nat.add_mod (v * _), h1.1.2, ← Nat.add_mod]; omega
          · rw [Nat.add_mod (v * _ + _), h1.2, ← Nat.add_mod]; omega
      have hG_iff : (f52ApplyG0 (maskF52 (fun y z => A (⟨0, by decide⟩, y, z))) v t y0 z0).testBit k = true ↔
          A (⟨0, by decide⟩, ya, za) = true := by
        unfold f52ApplyG0
        have hg : ∀ (L : List Nat) (acc : Nat),
            ((L.foldl (fun acc i => if (maskF52 (fun y z => A (⟨0, by decide⟩, y, z))).testBit i then
                acc ||| (1 <<< (5 * ((v * (i / 5) + y0) % 5) + ((v * (i % 5) + t * (i / 5) + z0) % 5))) else acc) acc).testBit k = true ↔
            acc.testBit k = true ∨ ∃ i ∈ L, (maskF52 (fun y z => A (⟨0, by decide⟩, y, z))).testBit i = true ∧
              5 * ((v * (i / 5) + y0) % 5) + ((v * (i % 5) + t * (i / 5) + z0) % 5) = k) := by
          intro L; induction L with | nil => intro acc; simp | cons x xs ih =>
            intro acc; simp only [List.foldl_cons, ih]; constructor
            · rintro (hacc | ⟨i, hi, hmi, heq⟩)
              · cases hmx : (maskF52 (fun y z => A (⟨0, by decide⟩, y, z))).testBit x with
                | false => simp only [hmx, Bool.false_eq_true, ↓reduceIte] at hacc; exact Or.inl hacc
                | true =>
                  simp only [hmx, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, testBit_1_shl, decide_eq_true_eq] at hacc
                  rcases hacc with h1 | h2; exact Or.inl h1; exact Or.inr ⟨x, List.mem_cons_self .., hmx, h2.symm⟩
              · exact Or.inr ⟨i, List.mem_cons_of_mem x hi, hmi, heq⟩
            · rintro (hacc | ⟨i, hi, hmi, heq⟩)
              · left; cases hmx : (maskF52 (fun y z => A (⟨0, by decide⟩, y, z))).testBit x <;> simp [Nat.testBit_or, hacc]
              · rcases List.mem_cons.mp hi with rfl | hxs
                · left; simp only [hmi, ↓reduceIte, Nat.testBit_or, testBit_1_shl, heq, decide_true, Bool.or_true]
                · exact Or.inr ⟨i, hxs, hmi, heq⟩
        rw [hg (List.range 25) 0]; simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range]
        constructor
        · rintro ⟨i, hi, hmi, heq⟩
          have h5i : 5 * (i / 5) + i % 5 = i := Nat.div_add_mod i 5
          have htbA := maskF52_testBit (fun y z => A (⟨0, by decide⟩, y, z)) ⟨i / 5, by omega⟩ ⟨i % 5, Nat.mod_lt _ (by decide)⟩
          dsimp only at htbA; rw [h5i] at htbA; rw [htbA] at hmi
          have hpair : (v * (i / 5) + y0) % 5 = k / 5 ∧ (v * (i % 5) + t * (i / 5) + z0) % 5 = k % 5 := by
            have := Nat.mod_lt (v * (i % 5) + t * (i / 5) + z0) (by decide : 0 < 5); omega
          obtain ⟨hy', hz'⟩ := (hfwd_inv (i / 5) (i % 5) (by omega) (Nat.mod_lt _ (by decide))).mp hpair
          have hfy : (⟨i / 5, by omega⟩ : Fin 5) = ya := Fin.ext hy'
          have hfz : (⟨i % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = za := Fin.ext hz'
          rwa [hfy, hfz] at hmi
        · intro hAa
          let idx := 5 * ya.val + za.val
          have hidx : idx < 25 := by have := ya.isLt; have := za.isLt; omega
          obtain ⟨h1_, h2_⟩ := (hfwd_inv ya.val za.val ya.isLt za.isLt).mpr ⟨rfl, rfl⟩
          refine ⟨idx, hidx, by dsimp only [idx]; rw [maskF52_testBit (fun y z => A (⟨0, by decide⟩, y, z)) ya za]; exact hAa, ?_⟩
          have hi1 : idx / 5 = ya.val := by dsimp only [idx]; have := za.isLt; omega
          have hi2 : idx % 5 = za.val := by dsimp only [idx]; have := za.isLt; omega
          rw [hi1, hi2, h1_, h2_]; omega
      cases hL : A (⟨0, by decide⟩, ya, za) <;> cases hR : (f52ApplyG0 (maskF52 (fun y z => A (⟨0, by decide⟩, y, z))) v t y0 z0).testBit k
      · rfl
      · exact absurd (hG_iff.mp hR) (by rw [hL]; decide)
      · exact absurd (hG_iff.mpr hL) (by rw [hR]; decide)
      · rfl
    · have hpow : 2 ^ 25 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have hG_lt : f52ApplyG0 (maskF52 (fun y z => A (⟨0, by decide⟩, y, z))) v t y0 z0 < 2 ^ 25 := by
        unfold f52ApplyG0
        have hg : ∀ (L : List Nat) (acc : Nat), acc < 2 ^ 25 →
            (L.foldl (fun acc i => if (maskF52 (fun y z => A (⟨0, by decide⟩, y, z))).testBit i then
              acc ||| (1 <<< (5 * ((v * (i / 5) + y0) % 5) + ((v * (i % 5) + t * (i / 5) + z0) % 5))) else acc) acc) < 2 ^ 25 := by
          intro L; induction L with | nil => intro _ h; exact h | cons x xs ih =>
            intro acc hacc; simp only [List.foldl_cons]; apply ih; split
            · apply Nat.or_lt_two_pow hacc; rw [Nat.shiftLeft_eq, Nat.one_mul]
              exact Nat.pow_lt_pow_right (by decide) (by have := Nat.mod_lt (v * (x / 5) + y0) (by decide : 0 < 5); have := Nat.mod_lt (v * (x % 5) + t * (x / 5) + z0) (by decide : 0 < 5); omega)
            · exact hacc
        exact hg (List.range 25) 0 (by decide)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (maskF52_lt _) hpow),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hG_lt hpow)]
  have hB_c1_cnt : countF52 (fun y z => B (⟨1, by decide⟩, y, z)) = 6 := by
    rw [← hc1]
    apply countF52_bijection (fun y z => B (⟨1, by decide⟩, y, z)) (fun y z => A (⟨1, by decide⟩, y, z))
      (fun q => ((heis5G0Auto vi ti (heis5Group.mul gShift (⟨1, by decide⟩, q.1, q.2))).2.1,
                 (heis5G0Auto vi ti (heis5Group.mul gShift (⟨1, by decide⟩, q.1, q.2))).2.2))
      (fun q => (⟨(v * q.1.val + y0) % 5, Nat.mod_lt _ (by decide)⟩,
                 ⟨(v * q.2.val + t * q.1.val + z0) % 5, Nat.mod_lt _ (by decide)⟩))
    · intro q
      have hlin := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp heis5G0_lin_inv_check
        v hv) t (List.mem_range.mpr ht)) ((q.1.val + (5 - y0) % 5) % 5) (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
        ((q.2.val + (5 - z0) % 5) % 5) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
      simp only [Bool.and_eq_true, beq_iff_eq] at hlin
      apply Prod.ext <;> apply Fin.ext <;> dsimp only [heis5G0Auto, heis5Group, gShift, vi, ti]
      · rw [Nat.add_comm ((5 - y0) % 5), Nat.add_mod (v * _), hlin.1.2, ← Nat.add_mod]; have := q.1.isLt; omega
      · simp only [Nat.zero_mul, Nat.add_zero]
        rw [Nat.add_comm ((5 - y0) % 5), Nat.add_comm ((5 - z0) % 5), Nat.add_mod (v * _ + _), hlin.2, ← Nat.add_mod]; have := q.2.isLt; omega
    · intro q
      have hlin := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp heis5G0_lin_inv_check
        v hv) t (List.mem_range.mpr ht)) q.1.val (List.mem_range.mpr q.1.isLt)) q.2.val (List.mem_range.mpr q.2.isLt)
      simp only [Bool.and_eq_true, beq_iff_eq] at hlin
      apply Prod.ext <;> apply Fin.ext <;> dsimp only [heis5G0Auto, heis5Group, gShift, vi, ti]
      · have hdy : ((5 - y0) % 5 + (v * q.1.val + y0) % 5) % 5 = (v * q.1.val) % 5 := by omega
        rw [hdy]; exact hlin.1.1.1
      · simp only [Nat.zero_mul, Nat.add_zero]
        have hdy : ((5 - y0) % 5 + (v * q.1.val + y0) % 5) % 5 = (v * q.1.val) % 5 := by omega
        have hdz : ((5 - z0) % 5 + (v * q.2.val + t * q.1.val + z0) % 5) % 5 = (v * q.2.val + t * q.1.val) % 5 := by omega
        rw [hdy, hdz]; exact hlin.1.1.2
    · intro q; rfl
  -- Step 2: Apply `heis5Psi k_p s_p` (IDENTITY on `C_0`, translates `C_1` into `f52Reps1`!)
  have htr1 := ((f52_capset_master _ (heis5_coset_is3APFree B hfreeB ⟨1, by decide⟩)).2 hB_c1_cnt).1
  unfold f52TransInReps1 at htr1
  simp only [List.any_eq_true, List.mem_range, List.contains_eq_mem, decide_eq_true_eq] at htr1
  rcases htr1 with ⟨sy, hsy, sz_, hsz_, hmemR1⟩
  let kp := (5 - sy) % 5
  let sp := (5 - sz_ + 2 * kp) % 5
  let C : Heis5 → Bool := fun p => B (heis5Psi kp sp p)
  have ⟨hcntC, hfreeC⟩ := heis5Psi_preserves kp sp (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) B hfreeB
  have hC_cnt : countHeis5 C = countHeis5 A := by rw [hcntC, hB_cnt]
  have hC_m0 : maskF52 (fun y z => C (⟨0, by decide⟩, y, z)) ∈ f52Reps0 := by
    have heq : (fun y z => C (⟨0, by decide⟩, y, z)) = (fun y z => B (⟨0, by decide⟩, y, z)) := by
      funext y z; dsimp only [C, heis5Psi]; congr 1; apply Prod.ext; rfl
      apply Prod.ext <;> (apply Fin.ext; simp [Nat.mod_eq_of_lt y.isLt, Nat.mod_eq_of_lt z.isLt])
    rw [heq, hB_c0]; exact hmemR0
  have hC_m1 : maskF52 (fun y z => C (⟨1, by decide⟩, y, z)) ∈ f52Reps1 := by
    have heq := heis5Psi_shift_c1 B sy sz_ hsy hsz_
    dsimp only at heq
    change maskF52 (fun y z => B (heis5Psi kp sp (⟨1, by decide⟩, y, z))) ∈ f52Reps1
    rw [heq]; exact hmemR1
  -- Step 3: Apply `heis5_all_160_pairs_le_25` to `(mC0, mC1) ∈ f52Reps0 × f52Reps1`!
  let m0 := maskF52 (fun y z => C (⟨0, by decide⟩, y, z))
  let m1 := maskF52 (fun y z => C (⟨1, by decide⟩, y, z))
  let m2 := maskF52 (fun y z => C (⟨2, by decide⟩, y, z))
  let m3 := maskF52 (fun y z => C (⟨3, by decide⟩, y, z))
  let m4 := maskF52 (fun y z => C (⟨4, by decide⟩, y, z))
  have hsumC : countHeis5 C = popN 25 m0 + popN 25 m1 + popN 25 m2 + popN 25 m3 + popN 25 m4 := by
    unfold countHeis5
    have hfin5 : List.finRange 5 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩] := by decide
    rw [hfin5]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    simp only [m0, m1, m2, m3, m4, popN_25_maskF52]; omega
  have hpop0 : popN 25 m0 = 6 :=
    beq_iff_eq.mp (List.all_eq_true.mp f52Reps0_pop6_chk m0 hC_m0)
  have hpop1 : popN 25 m1 = 6 :=
    beq_iff_eq.mp (List.all_eq_true.mp f52Reps1_pop6_chk m1 hC_m1)
  have hle2 : popN 25 m2 ≤ 6 := by rw [popN_25_maskF52]; exact (f52_capset_master _ (heis5_coset_is3APFree C hfreeC ⟨2, by decide⟩)).1
  have hle3 : popN 25 m3 ≤ 6 := by rw [popN_25_maskF52]; exact (f52_capset_master _ (heis5_coset_is3APFree C hfreeC ⟨3, by decide⟩)).1
  have hle4 : popN 25 m4 ≤ 6 := by rw [popN_25_maskF52]; exact (f52_capset_master _ (heis5_coset_is3APFree C hfreeC ⟨4, by decide⟩)).1
  have h25_bit : ∀ i < 25, all25Mask.testBit i = true := by
    intro i hi; have : all25Mask = 2 ^ 25 - 1 := rfl; rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
  let s2 := all25Mask &&& (all25Mask ^^^ heis5KillMask 0 m0 1 m1)
  let s3 := all25Mask &&& (all25Mask ^^^ heis5KillMid01 m0 m1)
  let s4 := all25Mask &&& (all25Mask ^^^ heis5KillMask 1 m1 0 m0)
  have hm2_sub : ∀ i < 25, m2.testBit i = true → s2.testBit i = true := by
    intro i hi hbi
    have htb := maskF52_testBit (fun y z => C (⟨2, by decide⟩, y, z)) ⟨i / 5, by omega⟩ ⟨i % 5, Nat.mod_lt _ (by decide)⟩
    dsimp only at htb; rw [Nat.div_add_mod i 5] at htb; rw [htb] at hbi
    have hnf : (heis5KillMask 0 m0 1 m1).testBit i = false := by
      cases hk' : (heis5KillMask 0 m0 1 m1).testBit i
      · rfl
      · have hkill := heis5KillMask_sound C hfreeC ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) i hi hk'
        change C (⟨2, by decide⟩, ⟨i / 5, by omega⟩, ⟨i % 5, Nat.mod_lt _ (by decide)⟩) = false at hkill
        rw [hbi] at hkill; cases hkill
    dsimp only [s2]; rw [Nat.testBit_and, h25_bit i hi, Bool.true_and, Nat.testBit_xor, h25_bit i hi, hnf]; rfl
  have hm3_sub : ∀ i < 25, m3.testBit i = true → s3.testBit i = true := by
    intro i hi hbi
    have htb := maskF52_testBit (fun y z => C (⟨3, by decide⟩, y, z)) ⟨i / 5, by omega⟩ ⟨i % 5, Nat.mod_lt _ (by decide)⟩
    dsimp only at htb; rw [Nat.div_add_mod i 5] at htb; rw [htb] at hbi
    have hnf : (heis5KillMid01 m0 m1).testBit i = false := by
      cases hk' : (heis5KillMid01 m0 m1).testBit i
      · rfl
      · have hkill := heis5KillMid01_sound C hfreeC i hi hk'
        rw [hbi] at hkill; cases hkill
    dsimp only [s3]; rw [Nat.testBit_and, h25_bit i hi, Bool.true_and, Nat.testBit_xor, h25_bit i hi, hnf]; rfl
  have hm4_sub : ∀ i < 25, m4.testBit i = true → s4.testBit i = true := by
    intro i hi hbi
    have htb := maskF52_testBit (fun y z => C (⟨4, by decide⟩, y, z)) ⟨i / 5, by omega⟩ ⟨i % 5, Nat.mod_lt _ (by decide)⟩
    dsimp only at htb; rw [Nat.div_add_mod i 5] at htb; rw [htb] at hbi
    have hnf : (heis5KillMask 1 m1 0 m0).testBit i = false := by
      cases hk' : (heis5KillMask 1 m1 0 m0).testBit i
      · rfl
      · have hkill := heis5KillMask_sound C hfreeC ⟨1, by decide⟩ ⟨0, by decide⟩ (by decide) i hi hk'
        change C (⟨4, by decide⟩, ⟨i / 5, by omega⟩, ⟨i % 5, Nat.mod_lt _ (by decide)⟩) = false at hkill
        rw [hbi] at hkill; cases hkill
    dsimp only [s4]; rw [Nat.testBit_and, h25_bit i hi, Bool.true_and, Nat.testBit_xor, h25_bit i hi, hnf]; rfl
  have hpair := List.all_eq_true.mp (List.all_eq_true.mp heis5_all_160_pairs_le_25 m0 hC_m0) m1 hC_m1
  unfold checkHeis5Pair at hpair
  dsimp only at hpair
  rw [← hC_cnt, hsumC, hpop0, hpop1]
  by_cases hfast : 12 + min 6 (popN 25 s2) + min 6 (popN 25 s3) + min 6 (popN 25 s4) ≤ 25
  · have h2s := popN_le_of_bits 25 m2 s2 hm2_sub
    have h3s := popN_le_of_bits 25 m3 s3 hm3_sub
    have h4s := popN_le_of_bits 25 m4 s4 hm4_sub
    omega
  · dsimp only [s2, s3, s4] at hfast
    simp only [hfast, ↓reduceIte] at hpair
    by_cases hk2_small : popN 25 m2 < 2
    · omega
    · have h1lev := checkSubsetsC2_sound m0 m1 s3 s4 (maskBitsList s2) 0 0 m2 hpair
        (List.nodup_range.filter _)
        (fun v hv => ⟨List.mem_range.mp (List.mem_filter.mp hv).1, Nat.zero_testBit v⟩)
        (maskF52_lt _) (by decide) rfl
        (fun _ _ h => by rw [Nat.zero_testBit] at h; cases h)
        (fun i hi hbi => Or.inr (List.mem_filter.mpr ⟨List.mem_range.mpr hi, hm2_sub i hi hbi⟩))
        (by omega) hle2
      have h3_le : popN 25 m3 ≤ popN 25 (s3 &&& (all25Mask ^^^ (heis5KillMask 2 m2 0 m0 ||| heis5KillMask 1 m1 2 m2))) := by
        apply popN_le_of_bits; intro i hi hbi
        have htb := maskF52_testBit (fun y z => C (⟨3, by decide⟩, y, z)) ⟨i / 5, by omega⟩ ⟨i % 5, Nat.mod_lt _ (by decide)⟩
        dsimp only at htb; rw [Nat.div_add_mod i 5] at htb; rw [htb] at hbi
        have hnf1 : (heis5KillMask 2 m2 0 m0).testBit i = false := by
          cases hk' : (heis5KillMask 2 m2 0 m0).testBit i
          · rfl
          · have hkill := heis5KillMask_sound C hfreeC ⟨2, by decide⟩ ⟨0, by decide⟩ (by decide) i hi hk'
            change C (⟨3, by decide⟩, ⟨i / 5, by omega⟩, ⟨i % 5, Nat.mod_lt _ (by decide)⟩) = false at hkill
            rw [hbi] at hkill; cases hkill
        have hnf2 : (heis5KillMask 1 m1 2 m2).testBit i = false := by
          cases hk' : (heis5KillMask 1 m1 2 m2).testBit i
          · rfl
          · have hkill := heis5KillMask_sound C hfreeC ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) i hi hk'
            change C (⟨3, by decide⟩, ⟨i / 5, by omega⟩, ⟨i % 5, Nat.mod_lt _ (by decide)⟩) = false at hkill
            rw [hbi] at hkill; cases hkill
        rw [Nat.testBit_and, hm3_sub i hi (by rw [← htb] at hbi; exact hbi), Bool.true_and,
            Nat.testBit_xor, h25_bit i hi, Nat.testBit_or, hnf1, hnf2]; rfl
      have h4_le : popN 25 m4 ≤ popN 25 (s4 &&& (all25Mask ^^^ heis5KillMask 0 m0 2 m2)) := by
        apply popN_le_of_bits; intro i hi hbi
        have htb := maskF52_testBit (fun y z => C (⟨4, by decide⟩, y, z)) ⟨i / 5, by omega⟩ ⟨i % 5, Nat.mod_lt _ (by decide)⟩
        dsimp only at htb; rw [Nat.div_add_mod i 5] at htb; rw [htb] at hbi
        have hnf1 : (heis5KillMask 0 m0 2 m2).testBit i = false := by
          cases hk' : (heis5KillMask 0 m0 2 m2).testBit i
          · rfl
          · have hkill := heis5KillMask_sound C hfreeC ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) i hi hk'
            change C (⟨4, by decide⟩, ⟨i / 5, by omega⟩, ⟨i % 5, Nat.mod_lt _ (by decide)⟩) = false at hkill
            rw [hbi] at hkill; cases hkill
        rw [Nat.testBit_and, hm4_sub i hi (by rw [← htb] at hbi; exact hbi), Bool.true_and,
            Nat.testBit_xor, h25_bit i hi, hnf1]; rfl
      omega

private theorem heis5_case1_any_two_C_le_25 (A : Heis5 → Bool) (hA : Prog3APFree heis5Group (fun p => A p = true))
    (x0 x1 : Fin 5) (hne : x0 ≠ x1)
    (hc0 : countF52 (fun y z => A (x0, y, z)) = 6)
    (hc1 : countF52 (fun y z => A (x1, y, z)) = 6) :
    countHeis5 A ≤ 25 := by
  -- Left-shift by `(x0, 0, 0)` so `C_{x0} ↦ C_0` and `C_{x1} ↦ C_d` (`d = (x1 - x0) % 5 ∈ 1..4`)!
  let B : Heis5 → Bool := fun p => A (heis5Group.mul (x0, ⟨0, by decide⟩, ⟨0, by decide⟩) p)
  have ⟨hcntB, hfreeB⟩ := heis5_left_shift_preserves A hA (x0, ⟨0, by decide⟩, ⟨0, by decide⟩)
  have hB_slice : ∀ x : Fin 5, countF52 (fun y z => B (x, y, z)) =
      countF52 (fun y z => A (⟨(x0.val + x.val) % 5, Nat.mod_lt _ (by decide)⟩, y, z)) := by
    intro x
    apply countF52_bijection _ _ (fun q => (q.1, ⟨(q.2.val + x0.val * q.1.val) % 5, Nat.mod_lt _ (by decide)⟩))
      (fun q => (q.1, ⟨(q.2.val + 25 - x0.val * q.1.val) % 5, Nat.mod_lt _ (by decide)⟩))
    · intro q; apply Prod.ext; rfl; apply Fin.ext; dsimp only
      have hle : x0.val * q.1.val ≤ 25 := Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt x0.isLt) (Nat.le_of_lt q.1.isLt)) (by decide)
      have := q.2.isLt; omega
    · intro q; apply Prod.ext; rfl; apply Fin.ext; dsimp only
      have hle : x0.val * q.1.val ≤ 25 := Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt x0.isLt) (Nat.le_of_lt q.1.isLt)) (by decide)
      have := q.2.isLt; omega
    · intro q; dsimp only [B, heis5Group]; congr 1; apply Prod.ext; rfl; apply Prod.ext
      · apply Fin.ext; simp [Nat.mod_eq_of_lt q.1.isLt]
      · apply Fin.ext; simp
  let d : Nat := (x1.val + 5 - x0.val) % 5
  have hd_mem : d ∈ ([1, 2, 3, 4] : List Nat) := by
    have hd_nz : d ≠ 0 := by intro h0; apply hne; apply Fin.ext; dsimp only [d] at h0; have := x0.isLt; have := x1.isLt; omega
    have hd_lt : d < 5 := Nat.mod_lt _ (by decide)
    have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases this with h | h | h | h <;> simp [h]
  -- Scale `x` by `d` via `C(p) := B (heis5ScaleX d p)` so `C_0` stays `C_0` and `C_1` gets `B ∩ C_d`!
  let C : Heis5 → Bool := fun p => B (heis5ScaleX d p)
  have ⟨hcntC, hfreeC⟩ := heis5ScaleX_preserves d hd_mem B hfreeB
  have hC_slice : ∀ x : Fin 5, countF52 (fun y z => C (x, y, z)) =
      countF52 (fun y z => B (⟨(d * x.val) % 5, Nat.mod_lt _ (by decide)⟩, y, z)) := by
    intro x
    let di := inv5 d
    have hd_c : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by simpa using hd_mem
    apply countF52_bijection _ _ (fun q => (q.1, ⟨(d * q.2.val) % 5, Nat.mod_lt _ (by decide)⟩))
      (fun q => (q.1, ⟨(di * q.2.val) % 5, Nat.mod_lt _ (by decide)⟩))
    · intro q; apply Prod.ext; rfl; apply Fin.ext; dsimp only [di]; have := q.2.isLt; rcases hd_c with h | h | h | h <;> (rw [h]; simp only [inv5]; omega)
    · intro q; apply Prod.ext; rfl; apply Fin.ext; dsimp only [di]; have := q.2.isLt; rcases hd_c with h | h | h | h <;> (rw [h]; simp only [inv5]; omega)
    · intro q; rfl
  have hC0 : countF52 (fun y z => C (⟨0, by decide⟩, y, z)) = 6 := by
    rw [hC_slice, hB_slice]; simp [Nat.mod_eq_of_lt x0.isLt, hc0]
  have hC1 : countF52 (fun y z => C (⟨1, by decide⟩, y, z)) = 6 := by
    rw [hC_slice, hB_slice]
    have hx1_eq : (⟨(x0.val + (d * 1) % 5) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = x1 := by
      apply Fin.ext; dsimp only [d]; have := x0.isLt; have := x1.isLt; omega
    rw [hx1_eq]; exact hc1
  rw [← hcntB, ← hcntC]
  exact heis5_case1_C0_C1_le_25 C hfreeC hC0 hC1

/-- **WORLD-FIRST MASTER CROWN (`Pillar 2B`):**
    Exact 3-AP-free extremal number in the finite Heisenberg group `Heis_3(𝔽_5)` (`|G| = 125`):
      `r_3^{prog}(Heis_3(𝔽_5)) = 25`!
    Lower bound: explicit 25-point quadratic graph `z ≡ x² + 3xy + 2y² (mod 5)`.
    Upper bound: Case 1 (2 cosets of size 6 in any of the 6 maximal abelian foliations → 160-pair
    orbit reduction & 1-level pure-kernel refutation) + Case 2 (≤ 1 coset of size 6 in all 6
    foliations → 5-line empty-column double-counting contradiction `25 ≤ 20`). -/
theorem heis_f5_prog3ap_exact_25 :
    (countHeis5 heis5W25 = 25 ∧ Prog3APFree heis5Group (fun p => heis5W25 p = true)) ∧
    (∀ A : Heis5 → Bool, Prog3APFree heis5Group (fun p => A p = true) → countHeis5 A ≤ 25) := by
  refine ⟨heis5_lower_25, fun A hA => ?_⟩
  by_cases hle25 : countHeis5 A ≤ 25
  · exact hle25
  · exfalso
    -- Helper: if ANY foliation `F_∞` or `F_m` has two fibers of size 6, Case 1 kills `|A| ≥ 26`!
    have hno_two_inf : ∀ B : Heis5 → Bool, Prog3APFree heis5Group (fun p => B p = true) →
        countHeis5 B = countHeis5 A →
        ∀ x0 x1 : Fin 5, x0 ≠ x1 →
          ¬ (countF52 (fun y z => B (x0, y, z)) = 6 ∧ countF52 (fun y z => B (x1, y, z)) = 6) := by
      intro B hB hcntB x0 x1 hne ⟨h0, h1⟩
      have := heis5_case1_any_two_C_le_25 B hB x0 x1 hne h0 h1; omega
    -- In `F_∞`, every slice has size `≤ 6` and at most ONE has size `6` ⇒ sum `≤ 26`, and some `x0` has size `6`!
    have hslice_le6 : ∀ (B : Heis5 → Bool), Prog3APFree heis5Group (fun p => B p = true) →
        ∀ x : Fin 5, countF52 (fun y z => B (x, y, z)) ≤ 6 := fun B hB x =>
      (f52_capset_master _ (heis5_coset_is3APFree B hB x)).1
    have hex_x0 : ∃ x0 : Fin 5, countF52 (fun y z => A (x0, y, z)) = 6 := by
      by_cases h : ∃ x0 : Fin 5, countF52 (fun y z => A (x0, y, z)) = 6
      · exact h
      · exfalso
        have hle5 : ∀ x : Fin 5, countF52 (fun y z => A (x, y, z)) ≤ 5 := by
          intro x; have h6 := hslice_le6 A hA x
          by_cases he : countF52 (fun y z => A (x, y, z)) = 6
          · exact False.elim (h ⟨x, he⟩)
          · omega
        have hsumA : countHeis5 A ≤ 25 := by
          unfold countHeis5
          have hfin5 : List.finRange 5 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩] := by decide
          rw [hfin5]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          have := hle5 ⟨0, by decide⟩; have := hle5 ⟨1, by decide⟩; have := hle5 ⟨2, by decide⟩
          have := hle5 ⟨3, by decide⟩; have := hle5 ⟨4, by decide⟩; omega
        omega
    rcases hex_x0 with ⟨x0, hx0_6⟩
    -- Shift `A` left by `(x0, 0, 0)` to `B` with `|B ∩ C_0| = 6`!
    let B : Heis5 → Bool := fun p => A (heis5Group.mul (x0, ⟨0, by decide⟩, ⟨0, by decide⟩) p)
    have ⟨hcntB, hfreeB⟩ := heis5_left_shift_preserves A hA (x0, ⟨0, by decide⟩, ⟨0, by decide⟩)
    have hB0_6 : countF52 (fun y z => B (⟨0, by decide⟩, y, z)) = 6 := by
      rw [← hx0_6]
      apply countF52_bijection _ _ (fun q => (q.1, ⟨(q.2.val + x0.val * q.1.val) % 5, Nat.mod_lt _ (by decide)⟩))
        (fun q => (q.1, ⟨(q.2.val + 25 - x0.val * q.1.val) % 5, Nat.mod_lt _ (by decide)⟩))
      · intro q; apply Prod.ext; rfl; apply Fin.ext; dsimp only
        have hle : x0.val * q.1.val ≤ 25 := Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt x0.isLt) (Nat.le_of_lt q.1.isLt)) (by decide)
        have := q.2.isLt; omega
      · intro q; apply Prod.ext; rfl; apply Fin.ext; dsimp only
        have hle : x0.val * q.1.val ≤ 25 := Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt x0.isLt) (Nat.le_of_lt q.1.isLt)) (by decide)
        have := q.2.isLt; omega
      · intro q; dsimp only [B, heis5Group]; congr 1
        apply Prod.ext
        · apply Fin.ext; dsimp only; simp [Nat.mod_eq_of_lt x0.isLt]
        · apply Prod.ext
          · apply Fin.ext; dsimp only; simp [Nat.mod_eq_of_lt q.1.isLt]
          · apply Fin.ext; dsimp only; simp
    -- Since `|B ∩ C_0| = 6`, every other slice `x ≠ 0` has `≤ 5` points ⇒ `countHeis5 B = 26`!
    have hB_ge26 : 26 ≤ countHeis5 B := by change 26 ≤ countHeis5 (fun p => A (heis5Group.mul (x0, ⟨0, by decide⟩, ⟨0, by decide⟩) p)); rw [hcntB]; omega
    have hB_eq_26 : countHeis5 B = 26 := by
      have hne0 : ∀ x : Fin 5, x ≠ ⟨0, by decide⟩ → countF52 (fun y z => B (x, y, z)) ≤ 5 := by
        intro x hx; have h6 := hslice_le6 B hfreeB x
        by_cases he : countF52 (fun y z => B (x, y, z)) = 6
        · exact False.elim (hno_two_inf B hfreeB hcntB ⟨0, by decide⟩ x hx.symm ⟨hB0_6, he⟩)
        · omega
      have hsumB : countHeis5 B ≤ 26 := by
        unfold countHeis5
        have hfin5 : List.finRange 5 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩] := by decide
        rw [hfin5]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
        have := hne0 ⟨1, by decide⟩ (by decide); have := hne0 ⟨2, by decide⟩ (by decide)
        have := hne0 ⟨3, by decide⟩ (by decide); have := hne0 ⟨4, by decide⟩ (by decide); omega
      omega
    -- By `f52_capset_master`, `B ∩ C_0` has an EMPTY COLUMN `y0 : Fin 5`!
    obtain ⟨y0, hy0_empty⟩ := ((f52_capset_master _ (heis5_coset_is3APFree B hfreeB ⟨0, by decide⟩)).2 hB0_6).2.1
    -- For EVERY foliation `F_m` (`m : Fin 5`), let `Bm(p) := B (heis5FoilInv m p)`:
    -- Its `c = y0` slice has size `≥ 5` (since at most ONE slice of `Bm` has size `6`, the other 4 sum to `≤ 21`, total = `26`!)!
    have hLm_ge5 : ∀ m : Fin 5,
        5 ≤ ((List.finRange 5).map fun x => ((List.finRange 5).map fun z =>
          if B (x, ⟨(y0.val + m.val * x.val) % 5, Nat.mod_lt _ (by decide)⟩, z) then 1 else 0).sum).sum := by
      intro m
      let Bm : Heis5 → Bool := fun p => B (heis5FoilInv m p)
      have ⟨hcntBm, hfreeBm⟩ := heis5Foil_preserves m B hfreeB
      -- First prove `countF52 (fun y z => Bm (y0, y, z)) ≥ 5`!
      have hBm_y0_ge5 : 5 ≤ countF52 (fun y z => Bm (y0, y, z)) :=
        fin5_excl_ge5 (fun x => countF52 (fun y z => Bm (x, y, z))) y0
          (hslice_le6 Bm hfreeBm)
          (hno_two_inf Bm hfreeBm (by rw [hcntBm, hcntB]))
          (by change countHeis5 Bm = 26; rw [hcntBm, hB_eq_26])
      -- Bijection between `Bm(y0, q1, q2)` and `B(x, y0 + m*x, z)`!
      have heq_cnt : countF52 (fun y z => Bm (y0, y, z)) =
          countF52 (fun x z => B (x, ⟨(y0.val + m.val * x.val) % 5, Nat.mod_lt _ (by decide)⟩, z)) := by
        apply countF52_bijection _ _
          (fun q =>
            let x : Fin 5 := ⟨(4 * q.1.val) % 5, Nat.mod_lt _ (by decide)⟩
            let y := (y0.val + m.val * x.val) % 5
            (x, ⟨(q.2.val + 2 * m.val * x.val * x.val + x.val * y) % 5, Nat.mod_lt _ (by decide)⟩))
          (fun p =>
            let y := (y0.val + m.val * p.1.val) % 5
            (⟨(4 * p.1.val) % 5, Nat.mod_lt _ (by decide)⟩,
             ⟨(p.2.val + 3 * m.val * p.1.val * p.1.val + 4 * p.1.val * y) % 5, Nat.mod_lt _ (by decide)⟩))
        · intro q; apply Prod.ext
          · apply Fin.ext; dsimp only; have := q.1.isLt; omega
          · apply Fin.ext; dsimp only
            have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp heis5Foil_check
              m.val (List.mem_range.mpr m.isLt)) y0.val (List.mem_range.mpr y0.isLt)) q.1.val (List.mem_range.mpr q.1.isLt)
            simp only [Bool.and_eq_true, beq_iff_eq] at h1
            have hz0 := h1.1.2
            have hsw : 2 * m.val * (4 * q.1.val % 5) * (4 * q.1.val % 5) + ((4 * q.1.val % 5) * ((y0.val + m.val * (4 * q.1.val % 5)) % 5) + (3 * m.val * (4 * q.1.val % 5) * (4 * q.1.val % 5) + 4 * (4 * q.1.val % 5) * ((y0.val + m.val * (4 * q.1.val % 5)) % 5))) =
                3 * m.val * (4 * q.1.val % 5) * (4 * q.1.val % 5) + 4 * (4 * q.1.val % 5) * ((y0.val + m.val * (4 * q.1.val % 5)) % 5) + 2 * m.val * (4 * q.1.val % 5) * (4 * q.1.val % 5) + (4 * q.1.val % 5) * ((y0.val + m.val * (4 * q.1.val % 5)) % 5) := by omega
            calc ((q.2.val + 2 * m.val * (4 * q.1.val % 5) * (4 * q.1.val % 5) + (4 * q.1.val % 5) * ((y0.val + m.val * (4 * q.1.val % 5)) % 5)) % 5 +
                  3 * m.val * (4 * q.1.val % 5) * (4 * q.1.val % 5) + 4 * (4 * q.1.val % 5) * ((y0.val + m.val * (4 * q.1.val % 5)) % 5)) % 5
                = (q.2.val + (2 * m.val * (4 * q.1.val % 5) * (4 * q.1.val % 5) + ((4 * q.1.val % 5) * ((y0.val + m.val * (4 * q.1.val % 5)) % 5) + (3 * m.val * (4 * q.1.val % 5) * (4 * q.1.val % 5) + 4 * (4 * q.1.val % 5) * ((y0.val + m.val * (4 * q.1.val % 5)) % 5))))) % 5 := by
                    rw [mod5_add_left2]; congr 1; omega
              _ = (q.2.val % 5 + 0) % 5 := by rw [hsw, Nat.add_mod q.2.val, hz0]
              _ = q.2.val := by rw [Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt q.2.isLt]
        · intro p; apply Prod.ext
          · apply Fin.ext; dsimp only; have := p.1.isLt; omega
          · apply Fin.ext; dsimp only
            have h44 : (4 * (4 * p.1.val % 5)) % 5 = p.1.val := by have := p.1.isLt; omega
            rw [h44]
            have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp heis5Foil_check
              m.val (List.mem_range.mpr m.isLt)) y0.val (List.mem_range.mpr y0.isLt)) ((4 * p.1.val) % 5) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
            simp only [Bool.and_eq_true, beq_iff_eq] at h1
            have hz0 := h1.1.2; rw [h44] at hz0
            have hsw : 3 * m.val * p.1.val * p.1.val + (4 * p.1.val * ((y0.val + m.val * p.1.val) % 5) + (2 * m.val * p.1.val * p.1.val + p.1.val * ((y0.val + m.val * p.1.val) % 5))) =
                3 * m.val * p.1.val * p.1.val + 4 * p.1.val * ((y0.val + m.val * p.1.val) % 5) + 2 * m.val * p.1.val * p.1.val + p.1.val * ((y0.val + m.val * p.1.val) % 5) := by omega
            calc ((p.2.val + 3 * m.val * p.1.val * p.1.val + 4 * p.1.val * ((y0.val + m.val * p.1.val) % 5)) % 5 +
                  2 * m.val * p.1.val * p.1.val + p.1.val * ((y0.val + m.val * p.1.val) % 5)) % 5
                = (p.2.val + (3 * m.val * p.1.val * p.1.val + (4 * p.1.val * ((y0.val + m.val * p.1.val) % 5) + (2 * m.val * p.1.val * p.1.val + p.1.val * ((y0.val + m.val * p.1.val) % 5))))) % 5 := by
                    rw [mod5_add_left2]; congr 1; omega
              _ = (p.2.val % 5 + 0) % 5 := by rw [hsw, Nat.add_mod p.2.val, hz0]
              _ = p.2.val := by rw [Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt p.2.isLt]
        · intro q; rfl
      change 5 ≤ countF52 (fun x z => B (x, ⟨(y0.val + m.val * x.val) % 5, Nat.mod_lt _ (by decide)⟩, z))
      rw [← heq_cnt]; exact hBm_y0_ge5
    -- **5-LINE DOUBLE-COUNTING KILL-SHOT (`25 ≤ 20`, Q.E.D.!!):**
    -- Sum `hLm_ge5` over all `m ∈ Fin 5` (`LHS ≥ 25`), swap sums `(m, x)` ↔ `(x, m)`:
    --   - for `x = 0`: `y0 + m*0 = y0`, so `B(0, y0, z) = false` (`hy0_empty`) → contributes `0`!
    --   - for `x ∈ {1, 2, 3, 4}`: `m ↦ (y0 + m*x) % 5` is a bijection `Fin 5 → Fin 5` → contributes `countF52 (B ∩ C_x)`!
    -- Therefore `25 ≤ ∑_{x ≠ 0} |B ∩ C_x| = |B| - |B ∩ C_0| = 26 - 6 = 20`, CONTRADICTION!!
    have hsum_ge25 : 25 ≤ ((List.finRange 5).map fun m =>
        ((List.finRange 5).map fun x => ((List.finRange 5).map fun z =>
          if B (x, ⟨(y0.val + m.val * x.val) % 5, Nat.mod_lt _ (by decide)⟩, z) then 1 else 0).sum).sum).sum := by
      have hfin5 : List.finRange 5 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩] := by decide
      rw [hfin5]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have h0 := hLm_ge5 ⟨0, by decide⟩; have h1 := hLm_ge5 ⟨1, by decide⟩
      have h2 := hLm_ge5 ⟨2, by decide⟩; have h3 := hLm_ge5 ⟨3, by decide⟩; have h4 := hLm_ge5 ⟨4, by decide⟩
      rw [hfin5] at h0 h1 h2 h3 h4
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h0 h1 h2 h3 h4
      omega
    rw [sum_fin_swap] at hsum_ge25
    -- Evaluate each `x ∈ {0, 1, 2, 3, 4}` term in the swapped sum!
    have hx_zero : ((List.finRange 5).map fun m => ((List.finRange 5).map fun z =>
        if B (⟨0, by decide⟩, ⟨(y0.val + m.val * 0) % 5, Nat.mod_lt _ (by decide)⟩, z) then 1 else 0).sum).sum = 0 := by
      have hz0 : ∀ m : Fin 5, ((List.finRange 5).map fun z =>
          if B (⟨0, by decide⟩, ⟨(y0.val + m.val * 0) % 5, Nat.mod_lt _ (by decide)⟩, z) then 1 else 0).sum = 0 := by
        intro m
        have hy_eq : (⟨(y0.val + m.val * 0) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = y0 := by
          apply Fin.ext; simp [Nat.mod_eq_of_lt y0.isLt]
        rw [hy_eq]
        have hzero : ∀ (L : List (Fin 5)), (L.map fun z => if B (⟨0, by decide⟩, y0, z) then 1 else 0).sum = 0 := by
          intro L; induction L with | nil => rfl | cons z zs ih => simp only [List.map_cons, List.sum_cons, hy0_empty z, ih]; rfl
        exact hzero (List.finRange 5)
      have hall0 : ∀ (L : List (Fin 5)), (L.map fun m => ((List.finRange 5).map fun z =>
          if B (⟨0, by decide⟩, ⟨(y0.val + m.val * 0) % 5, Nat.mod_lt _ (by decide)⟩, z) then 1 else 0).sum).sum = 0 := by
        intro L; induction L with | nil => rfl | cons m ms ih => rw [List.map_cons, List.sum_cons, hz0 m, ih]
      exact hall0 (List.finRange 5)
    have hx_nz : ∀ x : Fin 5, x.val ≠ 0 →
        ((List.finRange 5).map fun m => ((List.finRange 5).map fun z =>
          if B (x, ⟨(y0.val + m.val * x.val) % 5, Nat.mod_lt _ (by decide)⟩, z) then 1 else 0).sum).sum =
        countF52 (fun y z => B (x, y, z)) := by
      intro x hx
      let xi := inv5 x.val
      have hx_c : x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 := by have := x.isLt; omega
      exact countF52_bijection (fun m z => B (x, ⟨(y0.val + m.val * x.val) % 5, Nat.mod_lt _ (by decide)⟩, z))
        (fun y z => B (x, y, z))
        (fun q => (⟨(y0.val + q.1.val * x.val) % 5, Nat.mod_lt _ (by decide)⟩, q.2))
        (fun q => (⟨((q.1.val + 5 - y0.val) * xi) % 5, Nat.mod_lt _ (by decide)⟩, q.2))
        (fun q => Prod.ext (Fin.ext (by dsimp only [xi]; have := y0.isLt; have := q.1.isLt; rcases hx_c with h | h | h | h <;> (rw [h]; simp only [inv5]; omega))) rfl)
        (fun q => Prod.ext (Fin.ext (by dsimp only [xi]; have := y0.isLt; have := q.1.isLt; rcases hx_c with h | h | h | h <;> (rw [h]; simp only [inv5]; omega))) rfl)
        (fun _ => rfl)
    have hfin5 : List.finRange 5 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩] := by decide
    rw [hfin5] at hsum_ge25
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsum_ge25
    have hsum_eq : countF52 (fun y z => B (⟨0, by decide⟩, y, z)) +
        countF52 (fun y z => B (⟨1, by decide⟩, y, z)) + countF52 (fun y z => B (⟨2, by decide⟩, y, z)) +
        countF52 (fun y z => B (⟨3, by decide⟩, y, z)) + countF52 (fun y z => B (⟨4, by decide⟩, y, z)) = 26 := by
      rw [← hB_eq_26]; unfold countHeis5; rw [hfin5]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]; omega
    have hz := hx_zero; rw [hfin5] at hz; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hz
    have h1 := hx_nz ⟨1, by decide⟩ (by decide); rw [hfin5] at h1; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h1
    have h2 := hx_nz ⟨2, by decide⟩ (by decide); rw [hfin5] at h2; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h2
    have h3 := hx_nz ⟨3, by decide⟩ (by decide); rw [hfin5] at h3; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h3
    have h4 := hx_nz ⟨4, by decide⟩ (by decide); rw [hfin5] at h4; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h4
    omega

end LinearFrontier.P2bHeisenbergF5

