/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

0TH-2026-085 — PILLAR 1 (`OP-14B` / `B19` / `F04` / `F09` / `M04`):
FIRST ZERO-MATHLIB LEAN 4 UNCONDITIONAL LINEAR REVERSE ANALYTIC-TO-PARTITION/SLICE RANK
THEOREM FOR ALL TRILINEAR FORMS (3-TENSORS) OVER EVERY FINITE PRIME FIELD `𝔽_p` (`p ≥ 2`)!

1. **Zero-Mathlib `𝔽_p` Linear Algebra via Rank-1 Schur Peeling (`∀ p prime`):**
   - Exact prime-field arithmetic on `Fin p` with Bézout multiplicative inverse (`fpInv`).
   - Factorization matrix rank (`HasMatRankLe`, `matRank`), subadditivity (`matRank_add_le`),
     invariance under linear pullbacks (`matRank_bilinear_pullback_le`), exact biorthogonal
     rank-1 Schur peeling (`schur_peel_exists`), exact Rank-Nullity (`ker_card_mul_pow_rank`),
     and exact bilinear 4-way rank collapse (`bilinear_four_way_rank_collapse`).
2. **Lampert (2025, Discrete Analysis 2025:25) Lemmas 2.1 & 2.2 (Log-Free, Zero-Complex, `∀ p ≥ 2`):**
   - Exact dual rank-weighted zero-set identities:
       `∑_{(u,v) ∈ Z(f)} p^{rk(f[u])} = |U|·|V| = ∑_{(u,v) ∈ Z(f)} p^{rk(f⟨v⟩)}`.
   - Subspace extraction: if `|U|·|V| ≤ p^r · |Z(f)|`, there exists `v₀ ∈ V` such that the linear
     subspace `U' = ker(f⟨v₀⟩) ≤ U` satisfies BOTH `codim_U(U') ≤ r` AND
     `∑_{u ∈ U'} p^{rk(f[u])} < 2 · p^r · |U'|`.
   - Additive cover `G + G = U'`: EVERY `u ∈ U'` satisfies `rk(f[u]) ≤ 2r + 2` (`p ≥ 3`)
     and `rk(f[u]) ≤ 2r + 4` (`p = 2`).
3. **Schur-Complement Halving Theorem (`∀ p ≥ 2`, Including `𝔽_2`!) & Atkinson–Lloyd (`p > 2r+2`):**
   - **Schur-Complement Halving:** On ANY subspace of matrices with max rank `ρ` over ANY prime
     field `𝔽_p` (`p ≥ 2`), restricting to `ker(M₀ᵀ) × ker(M₀)` cuts max rank in half:
     `2 · rk(D_M) ≤ ρ`! Strong induction gives `srk(g) ≤ 4ρ` with ZERO field-size restriction!
   - **Atkinson–Lloyd Sharp Zero-Block (`p > ρ`):** Using the Leibniz determinant degree-`ρ`
     polynomial root bound over `𝔽_p`, proves `D_M ≡ 0`, slashing `srk(g) ≤ 2ρ`!
4. **Master Crown Theorem (`linear_reverse_analytic_to_partition_rank_all_primes`):**
   For EVERY prime `p`, EVERY `n₁ n₂ n₃ : Nat`, and EVERY trilinear form `f : 𝔽_p^{n₁} × 𝔽_p^{n₂} × 𝔽_p^{n₃} → 𝔽_p`
   with `p^{n₁ + n₂} ≤ p^r · |Z(f)|` (i.e., `arank(f) ≤ r`), `f` admits an explicit slice/partition-rank
   decomposition of size:
     - `≤ 5 * r + 4`  whenever `p > 2 * r + 2` (sharper than Lampert's `5r + 4 log_q(r+1) + 29`!),
     - `≤ 9 * r + 8`  for ALL odd primes `p ≥ 3` (zero logarithmic loss, degree `D = 1`!),
     - `≤ 9 * r + 16` for ALL primes `p ≥ 2` including `𝔽_2`!
   Paired with Lovett's forward bound (`lovett_forward_arank_le_srank`) and concrete non-vacuity
   + adversarial witnesses.

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/

namespace LinearFrontier.P1LinearReverseRank

/-! ### Part 0: Zero-Mathlib List & DecidableEq Helpers -/

theorem list_sum_map_const {α : Type} (L : List α) (c : Nat) :
    (L.map (fun _ => c)).sum = L.length * c := by
  induction L with
  | nil => simp
  | cons _ t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_mul, Nat.one_mul]; omega

theorem list_le_sum_of_mem {x : Nat} {L : List Nat} (h : x ∈ L) : x ≤ L.sum := by
  induction L with
  | nil => cases h
  | cons a t ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | ht
    · omega
    · have := ih ht; omega

theorem list_nodup_filter {α : Type} (P : α → Bool) {L : List α} (h : L.Nodup) :
    (L.filter P).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    cases hPa : P a with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih h.2
    | true =>
      simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩

theorem list_nodup_map {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {L : List α} (h : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih h.2⟩
    rcases List.mem_map.mp hm with ⟨b, hb, hfab⟩
    have := hinj b a hfab
    subst this; exact h.1 hb

theorem list_nodup_flatMap {α β : Type} {L : List α} {f : α → List β}
    (hL : L.Nodup)
    (hf : ∀ a ∈ L, (f a).Nodup)
    (hdisj : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∀ y, y ∈ f a → y ∉ f b) :
    (L.flatMap f).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hL
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (List.mem_cons_self ..),
      ih hL.2 (fun x hx => hf x (List.mem_cons_of_mem a hx))
              (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne),
      fun y hy z hz heq => ?_⟩
    subst heq
    rcases List.mem_flatMap.mp hz with ⟨b, hb, hyb⟩
    have hab : a ≠ b := fun h => hL.1 (h ▸ hb)
    exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) hab y hy hyb

theorem list_nodup_len_le {α : Type} [DecidableEq α] {a b : List α}
    (ha : a.Nodup) (hsub : ∀ x ∈ a, x ∈ b) : a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons c cs ih =>
    rw [List.nodup_cons] at ha
    have hc : c ∈ b := hsub c (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ cs, x ∈ b.erase c := fun x hx =>
      (List.mem_erase_of_ne (fun he : x = c => ha.1 (he ▸ hx))).mpr (hsub x (List.mem_cons_of_mem c hx))
    have h1 := ih ha.2 hsub'
    have h2 := List.length_erase_of_mem hc
    have h3 : 0 < b.length := List.length_pos_of_mem hc
    simp only [List.length_cons]; omega

/-! ### Part 1: Prime Field `𝔽_p` Arithmetic (Zero-Mathlib) -/

/-- Primality predicate in pure `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Prime field addition on `Fin p`. -/
def fpAdd {p : Nat} (a b : Fin p) : Fin p :=
  ⟨(a.val + b.val) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

/-- Prime field negation on `Fin p`. -/
def fpNeg {p : Nat} (a : Fin p) : Fin p :=
  if h : a.val = 0 then a
  else ⟨p - a.val, by have := a.isLt; omega⟩

/-- Prime field subtraction on `Fin p`. -/
def fpSub {p : Nat} (a b : Fin p) : Fin p := fpAdd a (fpNeg b)

/-- Prime field multiplication on `Fin p`. -/
def fpMul {p : Nat} (a b : Fin p) : Fin p :=
  ⟨(a.val * b.val) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

/-- Zero element in `Fin p` (requires `0 < p`). -/
def fpZero {p : Nat} (hp : 0 < p) : Fin p := ⟨0, hp⟩

/-- One element in `Fin p` (requires `2 ≤ p`). -/
def fpOne {p : Nat} (hp : 2 ≤ p) : Fin p := ⟨1, by omega⟩

/-- Modular exponentiation in `Nat`. -/
def natPowMod (a e p : Nat) : Nat :=
  match e with
  | 0 => 1 % p
  | k + 1 => (a * natPowMod a k p) % p

/-- Modular inverse via search on `0..p-1` (computable and total). -/
def fpInv {p : Nat} (a : Fin p) : Fin p :=
  match (List.range p).find? (fun x => (a.val * x) % p == 1) with
  | some x =>
      if h : x < p then ⟨x, h⟩ else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt⟩
  | none => ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt⟩

theorem fpAdd_val {p : Nat} (a b : Fin p) : (fpAdd a b).val = (a.val + b.val) % p := rfl
theorem fpMul_val {p : Nat} (a b : Fin p) : (fpMul a b).val = (a.val * b.val) % p := rfl

theorem fpAdd_comm {p : Nat} (a b : Fin p) : fpAdd a b = fpAdd b a := by
  apply Fin.ext; simp [fpAdd, Nat.add_comm]

theorem fpAdd_assoc {p : Nat} (a b c : Fin p) : fpAdd (fpAdd a b) c = fpAdd a (fpAdd b c) := by
  apply Fin.ext; simp only [fpAdd]; rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem fpAdd_zero {p : Nat} (hp : 0 < p) (a : Fin p) : fpAdd a (fpZero hp) = a := by
  apply Fin.ext; simp [fpAdd, fpZero, Nat.mod_eq_of_lt a.isLt]

theorem fpZero_add {p : Nat} (hp : 0 < p) (a : Fin p) : fpAdd (fpZero hp) a = a := by
  rw [fpAdd_comm, fpAdd_zero]

theorem fpAdd_neg {p : Nat} (hp : 0 < p) (a : Fin p) : fpAdd a (fpNeg a) = fpZero hp := by
  apply Fin.ext
  unfold fpAdd fpNeg fpZero
  by_cases h0 : a.val = 0
  · simp [h0]
  · simp only [h0, ↓reduceDIte]
    have hlt := a.isLt
    have hsum : a.val + (p - a.val) = p := by omega
    rw [hsum, Nat.mod_self]

theorem fpSub_self {p : Nat} (hp : 0 < p) (a : Fin p) : fpSub a a = fpZero hp :=
  fpAdd_neg hp a

theorem fpAdd_sub_cancel {p : Nat} (hp : 0 < p) (a b : Fin p) : fpSub (fpAdd a b) b = a := by
  unfold fpSub; rw [fpAdd_assoc, fpAdd_neg hp, fpAdd_zero]

theorem fpSub_add_cancel {p : Nat} (hp : 0 < p) (a b : Fin p) : fpAdd (fpSub a b) b = a := by
  unfold fpSub; rw [fpAdd_assoc, fpAdd_comm (fpNeg b) b, fpAdd_neg hp, fpAdd_zero]

theorem fpMul_comm {p : Nat} (a b : Fin p) : fpMul a b = fpMul b a := by
  apply Fin.ext; simp [fpMul, Nat.mul_comm]

theorem fpMul_assoc {p : Nat} (a b c : Fin p) : fpMul (fpMul a b) c = fpMul a (fpMul b c) := by
  apply Fin.ext; simp only [fpMul]; rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem fpMul_zero {p : Nat} (hp : 0 < p) (a : Fin p) : fpMul a (fpZero hp) = fpZero hp := by
  apply Fin.ext; simp [fpMul, fpZero]

theorem fpZero_mul {p : Nat} (hp : 0 < p) (a : Fin p) : fpMul (fpZero hp) a = fpZero hp := by
  rw [fpMul_comm, fpMul_zero]

theorem fpMul_one {p : Nat} (hp : 2 ≤ p) (a : Fin p) : fpMul a (fpOne hp) = a := by
  apply Fin.ext; simp [fpMul, fpOne, Nat.mod_eq_of_lt a.isLt]

theorem fpOne_mul {p : Nat} (hp : 2 ≤ p) (a : Fin p) : fpMul (fpOne hp) a = a := by
  rw [fpMul_comm, fpMul_one]

theorem fpMul_add {p : Nat} (a b c : Fin p) :
    fpMul a (fpAdd b c) = fpAdd (fpMul a b) (fpMul a c) := by
  apply Fin.ext
  simp only [fpMul, fpAdd]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod]

theorem fpAdd_mul {p : Nat} (a b c : Fin p) :
    fpMul (fpAdd a b) c = fpAdd (fpMul a c) (fpMul b c) := by
  rw [fpMul_comm, fpMul_add, fpMul_comm c a, fpMul_comm c b]

theorem fpNeg_mul {p : Nat} (hp : 0 < p) (a b : Fin p) :
    fpMul (fpNeg a) b = fpNeg (fpMul a b) := by
  have h0 : fpAdd (fpMul a b) (fpMul (fpNeg a) b) = fpZero hp := by
    rw [← fpAdd_mul, fpAdd_neg hp, fpZero_mul]
  have h2 := congrArg (fpAdd (fpNeg (fpMul a b))) h0
  rw [← fpAdd_assoc, fpAdd_comm (fpNeg (fpMul a b)) (fpMul a b), fpAdd_neg hp, fpZero_add, fpAdd_zero] at h2
  exact h2

theorem fpMul_neg {p : Nat} (hp : 0 < p) (a b : Fin p) :
    fpMul a (fpNeg b) = fpNeg (fpMul a b) := by
  rw [fpMul_comm, fpNeg_mul hp, fpMul_comm]

theorem fpNeg_add {p : Nat} (hp : 0 < p) (a b : Fin p) :
    fpNeg (fpAdd a b) = fpAdd (fpNeg a) (fpNeg b) := by
  have h0 : fpAdd (fpAdd a b) (fpAdd (fpNeg a) (fpNeg b)) = fpZero hp := by
    calc fpAdd (fpAdd a b) (fpAdd (fpNeg a) (fpNeg b))
        = fpAdd (fpAdd a (fpNeg a)) (fpAdd b (fpNeg b)) := by
            rw [fpAdd_assoc, ← fpAdd_assoc b (fpNeg a), fpAdd_comm b (fpNeg a),
                fpAdd_assoc (fpNeg a) b, ← fpAdd_assoc]
      _ = fpAdd (fpZero hp) (fpZero hp) := by rw [fpAdd_neg hp, fpAdd_neg hp]
      _ = fpZero hp := fpAdd_zero hp _
  have h2 := congrArg (fpAdd (fpNeg (fpAdd a b))) h0
  rw [← fpAdd_assoc, fpAdd_comm (fpNeg (fpAdd a b)), fpAdd_neg hp, fpZero_add, fpAdd_zero] at h2
  exact h2.symm

theorem fpNeg_zero {p : Nat} (hp : 0 < p) : fpNeg (fpZero hp) = fpZero hp := by
  apply Fin.ext; simp [fpNeg, fpZero]

theorem fpNeg_neg {p : Nat} (hp : 0 < p) (a : Fin p) : fpNeg (fpNeg a) = a := by
  have h := fpAdd_neg hp (fpNeg a)
  have h2 := congrArg (fpAdd a) h
  rw [← fpAdd_assoc, fpAdd_neg hp, fpZero_add, fpAdd_zero] at h2
  exact h2

theorem fpMul_sub {p : Nat} (hp : 0 < p) (a b c : Fin p) :
    fpMul a (fpSub b c) = fpSub (fpMul a b) (fpMul a c) := by
  unfold fpSub; rw [fpMul_add, fpMul_neg hp]

theorem fpSub_mul {p : Nat} (hp : 0 < p) (a b c : Fin p) :
    fpMul (fpSub a b) c = fpSub (fpMul a c) (fpMul b c) := by
  unfold fpSub; rw [fpAdd_mul, fpNeg_mul hp]

/-- Euclid / Bezout existence of modular inverse for any `0 < a < p` with `IsPrime p`. -/
theorem exists_mod_inv {p : Nat} (hp : IsPrime p) {a : Nat} (ha0 : 0 < a) (hap : a < p) :
    ∃ x < p, (a * x) % p = 1 := by
  have hgcd : Nat.gcd a p = 1 := by
    have hd : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
    rcases hp.2 (Nat.gcd a p) hd with h1 | hp'
    · exact h1
    · exfalso
      have hda : p ∣ a := hp' ▸ Nat.gcd_dvd_left a p
      have hle : p ≤ a := Nat.le_of_dvd ha0 hda
      omega
  -- Pure pigeonhole on x ↦ (a * x) % p over {0, ..., p-1}: injective implies surjective!
  -- First show injectivity: if (a * x) % p = (a * y) % p with x ≤ y < p, then p ∣ a * (y - x).
  have hprime_dvd : ∀ u v : Nat, p ∣ u * v → p ∣ u ∨ p ∣ v := by
    intro u v huv
    by_cases hu : p ∣ u
    · exact Or.inl hu
    · right
      have hg : Nat.gcd p u = 1 := by
        rcases hp.2 (Nat.gcd p u) (Nat.gcd_dvd_left p u) with h1 | hp'
        · exact h1
        · exact absurd (hp' ▸ Nat.gcd_dvd_right p u) hu
      exact (Nat.Coprime.dvd_of_dvd_mul_left hg huv)
  have hinj_le : ∀ x y : Nat, x < p → y < p → x ≤ y → (a * x) % p = (a * y) % p → x = y := by
    intro x y hx hy hxy heq
    have hdvd : p ∣ a * (y - x) := by
      rw [Nat.mul_sub]
      have hle : a * x ≤ a * y := Nat.mul_le_mul_left a hxy
      have h1 := Nat.div_add_mod (a * x) p
      have h2 := Nat.div_add_mod (a * y) p
      have hq : a * x / p ≤ a * y / p := Nat.div_le_div_right hle
      refine ⟨a * y / p - a * x / p, ?_⟩
      rw [Nat.mul_sub]; omega
    rcases hprime_dvd a (y - x) hdvd with hpa | hpyx
    · exfalso; have := Nat.le_of_dvd ha0 hpa; omega
    · by_cases h0 : y - x = 0
      · omega
      · exfalso; have := Nat.le_of_dvd (by omega) hpyx; omega
  have hinj : ∀ x y : Nat, x < p → y < p → (a * x) % p = (a * y) % p → x = y := by
    intro x y hx hy heq
    rcases Nat.le_total x y with hxy | hyx
    · exact hinj_le x y hx hy hxy heq
    · exact (hinj_le y x hy hx hyx heq.symm).symm
  -- Mapped list has length p, Nodup, elements in List.range p, hence 1 ∈ mapped list!
  let mapped := (List.range p).map (fun x => (a * x) % p)
  have hnd : mapped.Nodup := by
    have haux : ∀ L : List Nat, L.Nodup → (∀ x ∈ L, x < p) → (L.map (fun x => (a * x) % p)).Nodup := by
      intro L
      induction L with
      | nil => intro _ _; simp
      | cons c cs ih =>
        intro hndL hlt
        rw [List.nodup_cons] at hndL
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hndL.2 (fun z hz => hlt z (List.mem_cons_of_mem c hz))⟩
        rcases List.mem_map.mp hm with ⟨z, hz, hmod⟩
        have hzc := hinj z c (hlt z (List.mem_cons_of_mem c hz)) (hlt c (List.mem_cons_self ..)) hmod
        subst hzc; exact hndL.1 hz
    exact haux (List.range p) List.nodup_range (fun x hx => List.mem_range.mp hx)
  have hsub : ∀ z ∈ mapped, z ∈ List.range p := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨x, _, rfl⟩
    exact List.mem_range.mpr (Nat.mod_lt _ (by have := hp.1; omega))
  have h1mem : 1 ∈ mapped := Classical.byContradiction fun hnot => by
    have hsub' : ∀ w ∈ mapped, w ∈ (List.range p).erase 1 := fun w hw =>
      (List.mem_erase_of_ne (fun he : w = 1 => hnot (he ▸ hw))).mpr (hsub w hw)
    have hbound := list_nodup_len_le hnd hsub'
    have h1r : 1 ∈ List.range p := List.mem_range.mpr (by have := hp.1; omega)
    have her := List.length_erase_of_mem h1r
    have hpos : 0 < (List.range p).length := List.length_pos_of_mem h1r
    simp only [mapped, List.length_map, List.length_range] at hbound her hpos
    omega
  rcases List.mem_map.mp h1mem with ⟨x, hx, hax⟩
  exact ⟨x, List.mem_range.mp hx, hax⟩

theorem fpMul_inv {p : Nat} (hp : IsPrime p) {a : Fin p} (hne : a ≠ fpZero (by have := hp.1; omega)) :
    fpMul a (fpInv a) = fpOne hp.1 := by
  have ha0 : 0 < a.val := by
    cases Nat.eq_zero_or_pos a.val with
    | inl h0 => exact absurd (Fin.ext h0) hne
    | inr hpos => exact hpos
  obtain ⟨x, hxp, hax⟩ := exists_mod_inv hp ha0 a.isLt
  have hfind_isSome : ((List.range p).find? (fun y => (a.val * y) % p == 1)).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨x, List.mem_range.mpr hxp, by simp [hax]⟩
  unfold fpInv
  cases hf : (List.range p).find? (fun y => (a.val * y) % p == 1) with
  | none => simp [hf] at hfind_isSome
  | some y =>
    have hy_mem := List.mem_of_find?_eq_some hf
    have hy_lt : y < p := List.mem_range.mp hy_mem
    have hy_pred := List.find?_some hf
    simp only [beq_iff_eq] at hy_pred
    simp only [hy_lt, ↓reduceDIte]
    apply Fin.ext
    simp [fpMul, fpOne, hy_pred]

theorem fpInv_mul {p : Nat} (hp : IsPrime p) {a : Fin p} (hne : a ≠ fpZero (by have := hp.1; omega)) :
    fpMul (fpInv a) a = fpOne hp.1 := by
  rw [fpMul_comm]; exact fpMul_inv hp hne

theorem fpMul_eq_zero_iff {p : Nat} (hp : IsPrime p) (a b : Fin p) :
    fpMul a b = fpZero (by have := hp.1; omega) ↔
      a = fpZero (by have := hp.1; omega) ∨ b = fpZero (by have := hp.1; omega) := by
  have hp0 : 0 < p := by have := hp.1; omega
  constructor
  · intro h
    by_cases ha : a = fpZero hp0
    · exact Or.inl ha
    · right
      have h1 := congrArg (fpMul (fpInv a)) h
      rw [← fpMul_assoc, fpInv_mul hp ha, fpOne_mul hp.1, fpMul_zero hp0] at h1
      exact h1
  · intro h
    rcases h with rfl | rfl
    · exact fpZero_mul hp0 b
    · exact fpMul_zero hp0 a

/-! ### Part 2: Finite Sums over `Fin n` and `𝔽_p^n` Vector Space Operations -/

/-- Sum over `Fin n` in `𝔽_p`. -/
def fpSum {p : Nat} (hp : 0 < p) : {n : Nat} → (Fin n → Fin p) → Fin p
  | 0, _ => fpZero hp
  | n + 1, f => fpAdd (fpSum hp (fun i : Fin n => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)

theorem fpSum_zero {p : Nat} (hp : 0 < p) (n : Nat) :
    fpSum hp (fun _ : Fin n => fpZero hp) = fpZero hp := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [fpSum, ih, fpAdd_zero]

theorem fpSum_add {p : Nat} (hp : 0 < p) {n : Nat} (f g : Fin n → Fin p) :
    fpSum hp (fun i => fpAdd (f i) (g i)) = fpAdd (fpSum hp f) (fpSum hp g) := by
  induction n with
  | zero => simp [fpSum, fpAdd_zero]
  | succ n ih =>
    simp only [fpSum, ih]
    rw [fpAdd_assoc, ← fpAdd_assoc (fpSum hp (fun i : Fin n => g i.castSucc)),
        fpAdd_comm (fpSum hp (fun i : Fin n => g i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩),
        fpAdd_assoc (f ⟨n, Nat.lt_succ_self n⟩), ← fpAdd_assoc]

theorem fpSum_neg {p : Nat} (hp : 0 < p) {n : Nat} (f : Fin n → Fin p) :
    fpSum hp (fun i => fpNeg (f i)) = fpNeg (fpSum hp f) := by
  induction n with
  | zero => simp [fpSum, fpNeg_zero]
  | succ n ih => simp only [fpSum, ih, fpNeg_add hp]

theorem fpSum_sub {p : Nat} (hp : 0 < p) {n : Nat} (f g : Fin n → Fin p) :
    fpSum hp (fun i => fpSub (f i) (g i)) = fpSub (fpSum hp f) (fpSum hp g) := by
  unfold fpSub; rw [fpSum_add, fpSum_neg]

theorem fpSum_mul_left {p : Nat} (hp : 0 < p) {n : Nat} (c : Fin p) (f : Fin n → Fin p) :
    fpSum hp (fun i => fpMul c (f i)) = fpMul c (fpSum hp f) := by
  induction n with
  | zero => simp [fpSum, fpMul_zero]
  | succ n ih => simp only [fpSum, ih, fpMul_add]

theorem fpSum_mul_right {p : Nat} (hp : 0 < p) {n : Nat} (f : Fin n → Fin p) (c : Fin p) :
    fpSum hp (fun i => fpMul (f i) c) = fpMul (fpSum hp f) c := by
  induction n with
  | zero => simp [fpSum, fpZero_mul]
  | succ n ih => simp only [fpSum, ih, fpAdd_mul]

theorem fpSum_comm {p : Nat} (hp : 0 < p) {m n : Nat} (f : Fin m → Fin n → Fin p) :
    fpSum hp (fun i => fpSum hp (fun j => f i j)) = fpSum hp (fun j => fpSum hp (fun i => f i j)) := by
  induction m with
  | zero => simp [fpSum, fpSum_zero]
  | succ m ih =>
    simp only [fpSum]
    rw [ih, ← fpSum_add]

theorem fpSum_congr {p : Nat} (hp : 0 < p) {n : Nat} {f g : Fin n → Fin p}
    (h : ∀ i, f i = g i) : fpSum hp f = fpSum hp g := by
  have : f = g := funext h
  rw [this]

theorem fpSum_single {p : Nat} (hp : 0 < p) {n : Nat} (k : Fin n) (f : Fin n → Fin p)
    (hzero : ∀ i : Fin n, i ≠ k → f i = fpZero hp) :
    fpSum hp f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [fpSum]
    by_cases hk : k.val = n
    · have hkeq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
      subst hkeq
      have hrest : fpSum hp (fun i : Fin n => f i.castSucc) = fpZero hp := by
        rw [fpSum_congr hp (g := fun _ => fpZero hp) (fun i => hzero i.castSucc (by
          intro heq; have hval : i.val = n := congrArg Fin.val heq; have := i.isLt; omega))]
        exact fpSum_zero hp n
      rw [hrest, fpZero_add]
    · have hklt : k.val < n := by have := k.isLt; omega
      let k' : Fin n := ⟨k.val, hklt⟩
      have hlast : f ⟨n, Nat.lt_succ_self n⟩ = fpZero hp :=
        hzero ⟨n, Nat.lt_succ_self n⟩ (fun heq => hk (congrArg Fin.val heq).symm)
      rw [hlast, fpAdd_zero]
      have hih := ih k' (fun i => f i.castSucc) (fun i hi =>
        hzero i.castSucc (fun heq => hi (Fin.ext (by have := congrArg Fin.val heq; exact this))))
      exact hih

/-- Sum splitting `Fin (a + b)` into `Fin a` + `Fin b`. -/
theorem fpSum_fin_add {p : Nat} (hp : 0 < p) {a b : Nat} (f : Fin (a + b) → Fin p) :
    fpSum hp f = fpAdd (fpSum hp (fun i : Fin a => f ⟨i.val, by omega⟩))
                       (fpSum hp (fun j : Fin b => f ⟨a + j.val, by omega⟩)) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, fpSum, fpAdd_zero]
    rfl
  | succ b ih =>
    have hstep : fpSum hp f =
        fpAdd (fpSum hp (fun i : Fin (a + b) => f i.castSucc))
              (f ⟨a + b, Nat.lt_succ_self (a + b)⟩) := rfl
    rw [hstep, ih (fun i : Fin (a + b) => f i.castSucc)]
    simp only [fpSum, fpAdd_assoc]
    rfl

/-- Vector space `𝔽_p^n`. -/
abbrev Vec (p n : Nat) := Fin n → Fin p

instance instDecidableEqVec {p n : Nat} : DecidableEq (Vec p n) := fun u v =>
  if h : (List.finRange n).all (fun i => u i == v i) = true then
    isTrue (funext fun i => beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_finRange i)))
  else
    isFalse (fun heq => h (List.all_eq_true.mpr (fun i _ => beq_iff_eq.mpr (congrFun heq i))))

/-- Matrix `𝔽_p^{m × n}`. -/
abbrev Mat (p m n : Nat) := Fin m → Fin n → Fin p

def vzero {p n : Nat} (hp : 0 < p) : Vec p n := fun _ => fpZero hp
def vadd {p n : Nat} (u v : Vec p n) : Vec p n := fun i => fpAdd (u i) (v i)
def vneg {p n : Nat} (u : Vec p n) : Vec p n := fun i => fpNeg (u i)
def vsub {p n : Nat} (u v : Vec p n) : Vec p n := fun i => fpSub (u i) (v i)
def vsmul {p n : Nat} (c : Fin p) (u : Vec p n) : Vec p n := fun i => fpMul c (u i)
def vbasis {p n : Nat} (hp : 2 ≤ p) (k : Fin n) : Vec p n :=
  fun i => if i = k then fpOne hp else fpZero (by omega)

def vdot {p n : Nat} (hp : 0 < p) (u v : Vec p n) : Fin p :=
  fpSum hp (fun i => fpMul (u i) (v i))

def matZero {p m n : Nat} (hp : 0 < p) : Mat p m n := fun _ _ => fpZero hp
def matAdd {p m n : Nat} (A B : Mat p m n) : Mat p m n := fun i j => fpAdd (A i j) (B i j)
def matSub {p m n : Nat} (A B : Mat p m n) : Mat p m n := fun i j => fpSub (A i j) (B i j)
def matSmul {p m n : Nat} (c : Fin p) (A : Mat p m n) : Mat p m n := fun i j => fpMul c (A i j)
def matT {p m n : Nat} (A : Mat p m n) : Mat p n m := fun j i => A i j
def matMulVec {p m n : Nat} (hp : 0 < p) (A : Mat p m n) (w : Vec p n) : Vec p m :=
  fun i => vdot hp (A i) w

/-- Bilinear pairing `⟨v, M w⟩`. -/
def bilin {p m n : Nat} (hp : 0 < p) (M : Mat p m n) (v : Vec p m) (w : Vec p n) : Fin p :=
  vdot hp v (matMulVec hp M w)

theorem bilin_eq_double_sum {p m n : Nat} (hp : 0 < p) (M : Mat p m n) (v : Vec p m) (w : Vec p n) :
    bilin hp M v w = fpSum hp (fun i => fpSum hp (fun j => fpMul (v i) (fpMul (M i j) (w j)))) := by
  unfold bilin vdot matMulVec
  exact fpSum_congr hp (fun i => (fpSum_mul_left hp (v i) _).symm)

theorem bilin_add_left {p m n : Nat} (hp : 0 < p) (M : Mat p m n) (v1 v2 : Vec p m) (w : Vec p n) :
    bilin hp M (vadd v1 v2) w = fpAdd (bilin hp M v1 w) (bilin hp M v2 w) := by
  unfold bilin vdot vadd
  rw [← fpSum_add]
  exact fpSum_congr hp (fun i => fpAdd_mul ..)

theorem bilin_add_right {p m n : Nat} (hp : 0 < p) (M : Mat p m n) (v : Vec p m) (w1 w2 : Vec p n) :
    bilin hp M v (vadd w1 w2) = fpAdd (bilin hp M v w1) (bilin hp M v w2) := by
  unfold bilin vdot matMulVec vadd
  rw [← fpSum_add]
  refine fpSum_congr hp (fun i => ?_)
  dsimp only [vdot]
  rw [← fpMul_add, ← fpSum_add]
  exact congrArg (fpMul (v i)) (fpSum_congr hp (fun j => fpMul_add ..))

theorem bilin_smul_left {p m n : Nat} (hp : 0 < p) (M : Mat p m n) (c : Fin p) (v : Vec p m) (w : Vec p n) :
    bilin hp M (vsmul c v) w = fpMul c (bilin hp M v w) := by
  unfold bilin vdot vsmul
  rw [← fpSum_mul_left]
  exact fpSum_congr hp (fun i => fpMul_assoc ..)

theorem bilin_smul_right {p m n : Nat} (hp : 0 < p) (M : Mat p m n) (v : Vec p m) (c : Fin p) (w : Vec p n) :
    bilin hp M v (vsmul c w) = fpMul c (bilin hp M v w) := by
  unfold bilin vdot matMulVec vsmul
  rw [← fpSum_mul_left]
  refine fpSum_congr hp (fun i => ?_)
  dsimp only [vdot]
  have h1 : fpSum hp (fun j => fpMul (M i j) (fpMul c (w j))) =
      fpMul c (fpSum hp (fun j => fpMul (M i j) (w j))) := by
    rw [← fpSum_mul_left]
    exact fpSum_congr hp (fun j => by rw [← fpMul_assoc, fpMul_comm (M i j) c, fpMul_assoc])
  rw [h1, ← fpMul_assoc, fpMul_comm (v i) c, fpMul_assoc]

theorem bilin_matAdd {p m n : Nat} (hp : 0 < p) (A B : Mat p m n) (v : Vec p m) (w : Vec p n) :
    bilin hp (matAdd A B) v w = fpAdd (bilin hp A v w) (bilin hp B v w) := by
  rw [bilin_eq_double_sum, bilin_eq_double_sum, bilin_eq_double_sum, ← fpSum_add]
  refine fpSum_congr hp (fun i => ?_)
  rw [← fpSum_add]
  exact fpSum_congr hp (fun j => by unfold matAdd; rw [fpAdd_mul, fpMul_add])

theorem bilin_sub_left {p m n : Nat} (hp : 0 < p) (M : Mat p m n) (v1 v2 : Vec p m) (w : Vec p n) :
    bilin hp M (vsub v1 v2) w = fpSub (bilin hp M v1 w) (bilin hp M v2 w) := by
  unfold vsub fpSub
  have hv : (fun i => fpAdd (v1 i) (fpNeg (v2 i))) = vadd v1 (vneg v2) := rfl
  change bilin hp M (vadd v1 (vneg v2)) w = _
  rw [bilin_add_left]
  congr 1
  unfold bilin vdot vneg
  rw [← fpSum_neg]
  exact fpSum_congr hp (fun i => fpNeg_mul hp ..)

theorem bilin_sub_right {p m n : Nat} (hp : 0 < p) (M : Mat p m n) (v : Vec p m) (w1 w2 : Vec p n) :
    bilin hp M v (vsub w1 w2) = fpSub (bilin hp M v w1) (bilin hp M v w2) := by
  unfold vsub fpSub
  change bilin hp M v (vadd w1 (vneg w2)) = _
  rw [bilin_add_right]
  congr 1
  unfold bilin vdot matMulVec vneg
  rw [← fpSum_neg]
  refine fpSum_congr hp (fun i => ?_)
  dsimp only [vdot]
  rw [← fpMul_neg hp, ← fpSum_neg]
  exact congrArg (fpMul (v i)) (fpSum_congr hp (fun j => fpMul_neg hp ..))

theorem bilin_basis {p m n : Nat} (hp : 2 ≤ p) (M : Mat p m n) (i : Fin m) (j : Fin n) :
    bilin (by omega) M (vbasis hp i) (vbasis hp j) = M i j := by
  have hp0 : 0 < p := by omega
  rw [bilin_eq_double_sum]
  rw [fpSum_single hp0 i _ (fun i' hi' => by
    simp only [vbasis, hi', ↓reduceIte]
    rw [fpSum_congr hp0 (g := fun _ => fpZero hp0) (fun j' => fpZero_mul hp0 _), fpSum_zero])]
  rw [fpSum_single hp0 j _ (fun j' hj' => by
    simp only [vbasis, hj', ↓reduceIte, fpMul_zero hp0])]
  simp [vbasis, fpOne_mul hp, fpMul_one hp]

theorem vdot_basis_left {p n : Nat} (hp : 2 ≤ p) (k : Fin n) (v : Vec p n) :
    vdot (by omega) (vbasis hp k) v = v k := by
  have hp0 : 0 < p := by omega
  unfold vdot
  rw [fpSum_single hp0 k _ (fun i hi => by simp [vbasis, hi, fpZero_mul hp0])]
  simp [vbasis, fpOne_mul hp]

theorem vdot_basis_right {p n : Nat} (hp : 2 ≤ p) (v : Vec p n) (k : Fin n) :
    vdot (by omega) v (vbasis hp k) = v k := by
  have hp0 : 0 < p := by omega
  unfold vdot
  rw [fpSum_single hp0 k _ (fun i hi => by simp [vbasis, hi, fpMul_zero hp0])]
  simp [vbasis, fpMul_one hp]

theorem matMulVec_basis {p m n : Nat} (hp : 2 ≤ p) (M : Mat p m n) (j : Fin n) (i : Fin m) :
    matMulVec (by omega) M (vbasis hp j) i = M i j :=
  vdot_basis_right hp (M i) j

/-! ### Part 3: Factorization Matrix Rank & Exact Rank-1 Schur Peeling -/

/-- Matrix `M` has factorization rank `≤ r`: `M i j = ∑_{k < r} L k i · R k j`. -/
def HasMatRankLe {p m n : Nat} (hp : 0 < p) (M : Mat p m n) (r : Nat) : Prop :=
  ∃ (L : Fin r → Vec p m) (R : Fin r → Vec p n),
    ∀ i j, M i j = fpSum hp (fun k => fpMul (L k i) (R k j))

theorem hasMatRankLe_zero_iff {p m n : Nat} (hp : 0 < p) (M : Mat p m n) :
    HasMatRankLe hp M 0 ↔ ∀ i j, M i j = fpZero hp := by
  constructor
  · rintro ⟨L, R, h⟩ i j; rw [h i j]; rfl
  · intro h; exact ⟨Fin.elim0, Fin.elim0, fun i j => by rw [h i j]; rfl⟩

theorem hasMatRankLe_mono {p m n : Nat} (hp : 0 < p) {M : Mat p m n} {r1 r2 : Nat}
    (hle : r1 ≤ r2) (h : HasMatRankLe hp M r1) : HasMatRankLe hp M r2 := by
  rcases h with ⟨L, R, hM⟩
  refine ⟨fun k => if hk : k.val < r1 then L ⟨k.val, hk⟩ else vzero hp,
          fun k => if hk : k.val < r1 then R ⟨k.val, hk⟩ else vzero hp, fun i j => ?_⟩
  rw [hM i j]
  have hsplit : r2 = r1 + (r2 - r1) := by omega
  let f : Fin r2 → Fin p := fun k =>
    fpMul (if hk : k.val < r1 then L ⟨k.val, hk⟩ i else fpZero hp)
          (if hk : k.val < r1 then R ⟨k.val, hk⟩ j else fpZero hp)
  have heq : fpSum hp (fun k : Fin r2 =>
      fpMul ((if hk : k.val < r1 then L ⟨k.val, hk⟩ else vzero hp) i)
            ((if hk : k.val < r1 then R ⟨k.val, hk⟩ else vzero hp) j)) = fpSum hp f := by
    refine fpSum_congr hp (fun k => ?_)
    by_cases hk : k.val < r1 <;> simp [f, hk, vzero]
  rw [heq]
  have hcast : ∀ (a b : Nat) (he : r2 = a + b),
      fpSum hp f = fpAdd (fpSum hp (fun k : Fin a => f ⟨k.val, by omega⟩))
                         (fpSum hp (fun k : Fin b => f ⟨a + k.val, by omega⟩)) := by
    intro a b he; subst he; exact fpSum_fin_add hp f
  rw [hcast r1 (r2 - r1) hsplit]
  have h1 : fpSum hp (fun k : Fin r1 => f ⟨k.val, by omega⟩) =
      fpSum hp (fun k : Fin r1 => fpMul (L k i) (R k j)) :=
    fpSum_congr hp (fun k => by simp [f, k.isLt])
  have h2 : fpSum hp (fun k : Fin (r2 - r1) => f ⟨r1 + k.val, by omega⟩) = fpZero hp := by
    rw [fpSum_congr hp (g := fun _ => fpZero hp) (fun k => by
      have hnot : ¬ (r1 + k.val < r1) := by omega
      simp [f, hnot, fpZero_mul hp])]
    exact fpSum_zero hp _
  rw [h1, h2, fpAdd_zero]

theorem hasMatRankLe_add {p m n : Nat} (hp : 0 < p) {A B : Mat p m n} {r1 r2 : Nat}
    (hA : HasMatRankLe hp A r1) (hB : HasMatRankLe hp B r2) :
    HasMatRankLe hp (matAdd A B) (r1 + r2) := by
  rcases hA with ⟨LA, RA, hA⟩
  rcases hB with ⟨LB, RB, hB⟩
  refine ⟨fun k => if hk : k.val < r1 then LA ⟨k.val, hk⟩ else LB ⟨k.val - r1, by omega⟩,
          fun k => if hk : k.val < r1 then RA ⟨k.val, hk⟩ else RB ⟨k.val - r1, by omega⟩,
          fun i j => ?_⟩
  rw [fpSum_fin_add hp]
  unfold matAdd; rw [hA i j, hB i j]
  congr 1
  · exact fpSum_congr hp (fun k => by simp [k.isLt])
  · exact fpSum_congr hp (fun k => by
      have hnot : ¬ (r1 + k.val < r1) := by omega
      simp [hnot])

theorem hasMatRankLe_neg {p m n : Nat} (hp : 0 < p) {A : Mat p m n} {r : Nat}
    (hA : HasMatRankLe hp A r) : HasMatRankLe hp (fun i j => fpNeg (A i j)) r := by
  rcases hA with ⟨L, R, hA⟩
  refine ⟨fun k => vneg (L k), R, fun i j => ?_⟩
  dsimp only [vneg]
  rw [hA i j, ← fpSum_neg]
  exact fpSum_congr hp (fun k => (fpNeg_mul hp _ _).symm)

theorem hasMatRankLe_bilin_pullback {p m n a b : Nat} (hp : 0 < p) {M : Mat p m n} {r : Nat}
    (hM : HasMatRankLe hp M r) (U : Fin a → Vec p m) (W : Fin b → Vec p n) :
    HasMatRankLe hp (fun i j => bilin hp M (U i) (W j)) r := by
  rcases hM with ⟨L, R, hM⟩
  refine ⟨fun k i => vdot hp (U i) (L k), fun k j => vdot hp (R k) (W j), fun i j => ?_⟩
  dsimp only
  rw [bilin_eq_double_sum]
  have step1 : fpSum hp (fun x => fpSum hp (fun y => fpMul (U i x) (fpMul (M x y) (W j y)))) =
      fpSum hp (fun x => fpSum hp (fun y => fpSum hp (fun k =>
        fpMul (fpMul (U i x) (L k x)) (fpMul (R k y) (W j y))))) := by
    refine fpSum_congr hp (fun x => fpSum_congr hp (fun y => ?_))
    rw [hM x y, ← fpSum_mul_right, ← fpSum_mul_left]
    exact fpSum_congr hp (fun k => by rw [fpMul_assoc, fpMul_assoc, ← fpMul_assoc (L k x)])
  rw [step1]
  have swap1 : ∀ x, fpSum hp (fun y => fpSum hp (fun k =>
      fpMul (fpMul (U i x) (L k x)) (fpMul (R k y) (W j y)))) =
      fpSum hp (fun k => fpSum hp (fun y =>
        fpMul (fpMul (U i x) (L k x)) (fpMul (R k y) (W j y)))) := fun x => fpSum_comm hp _
  rw [fpSum_congr hp swap1, fpSum_comm hp]
  refine fpSum_congr hp (fun k => ?_)
  unfold vdot
  rw [← fpSum_mul_right]
  refine fpSum_congr hp (fun x => ?_)
  exact fpSum_mul_left hp (fpMul (U i x) (L k x)) _

/-- A matrix `M` has a biorthogonal `r × r` identity witness `(V, Z)` if `⟨V i, M (Z j)⟩ = δ_{i,j}`. -/
def HasBiorthogonal {p m n : Nat} (hp : 2 ≤ p) (M : Mat p m n) (r : Nat) : Prop :=
  ∃ (V : Fin r → Vec p m) (Z : Fin r → Vec p n),
    ∀ i j : Fin r, bilin (by omega) M (V i) (Z j) = if i = j then fpOne hp else fpZero (by omega)

/-- Biorthogonal witnesses exist ONLY for `r ≤ r'` whenever `HasMatRankLe M r'`,
    proved via zero-Mathlib rank-1 Gram elimination on the `r × r` identity matrix! -/
theorem identity_mat_rank_ge {p : Nat} (hp : IsPrime p) :
    ∀ (r r' : Nat), HasMatRankLe (by have := hp.1; omega)
      (fun (i j : Fin r) => if i = j then fpOne hp.1 else fpZero (by have := hp.1; omega)) r' →
      r ≤ r' := by
  have hp0 : 0 < p := by have := hp.1; omega
  intro r
  induction r with
  | zero => intro _ _; exact Nat.zero_le _
  | succ r ih =>
    intro r' hrank
    cases r' with
    | zero =>
      rw [hasMatRankLe_zero_iff] at hrank
      have h00 := hrank ⟨0, Nat.zero_lt_succ r⟩ ⟨0, Nat.zero_lt_succ r⟩
      simp only [↓reduceIte] at h00
      have hval := congrArg Fin.val h00
      simp [fpOne, fpZero] at hval
    | succ r' =>
      rcases hrank with ⟨L, R, hI⟩
      -- Look at entry (0, 0): 1 = ∑_{k : Fin (r'+1)} L k 0 · R k 0, so some k₀ has L k₀ 0 ≠ 0!
      have h00 : fpOne hp.1 = fpSum hp0 (fun k : Fin (r' + 1) =>
          fpMul (L k ⟨0, Nat.zero_lt_succ r⟩) (R k ⟨0, Nat.zero_lt_succ r⟩)) := by
        simpa using hI ⟨0, Nat.zero_lt_succ r⟩ ⟨0, Nat.zero_lt_succ r⟩
      have hex : ∃ k0 : Fin (r' + 1), L k0 ⟨0, Nat.zero_lt_succ r⟩ ≠ fpZero hp0 :=
        Classical.byContradiction fun hall => by
          have hall' : ∀ k : Fin (r' + 1), L k ⟨0, Nat.zero_lt_succ r⟩ = fpZero hp0 := fun k =>
            Classical.byContradiction fun hne => hall ⟨k, hne⟩
          have hz : fpSum hp0 (fun k : Fin (r' + 1) =>
              fpMul (L k ⟨0, Nat.zero_lt_succ r⟩) (R k ⟨0, Nat.zero_lt_succ r⟩)) = fpZero hp0 := by
            rw [fpSum_congr hp0 (g := fun _ => fpZero hp0) (fun k => by rw [hall' k, fpZero_mul hp0])]
            exact fpSum_zero hp0 _
          rw [hz] at h00
          have := congrArg Fin.val h00; simp [fpOne, fpZero] at this
      rcases hex with ⟨k0, hk0⟩
      -- Eliminate factor k0 using row 0: since for j > 0, ∑_k L k 0 · R k j = 0,
      -- R k0 j = - (L k0 0)^{-1} · ∑_{k ≠ k0} L k 0 · R k j!
      -- Substituting into row i > 0, col j > 0 expresses I_r as a sum of r' outer products!
      let invL0 := fpInv (L k0 ⟨0, Nat.zero_lt_succ r⟩)
      -- Bijection `skipK0 : Fin r' → Fin (r' + 1)` skipping `k0`
      let skip : Fin r' → Fin (r' + 1) := fun t =>
        if t.val < k0.val then ⟨t.val, by omega⟩ else ⟨t.val + 1, by omega⟩
      have hskip_sum : ∀ f : Fin (r' + 1) → Fin p,
          fpSum hp0 f = fpAdd (f k0) (fpSum hp0 (fun t : Fin r' => f (skip t))) := by
        intro f
        -- Prove via splitting at k0.val!
        have hsp : r' + 1 = k0.val + (1 + (r' - k0.val)) := by have := k0.isLt; omega
        have h1 : ∀ (m a b : Nat) (he : m = a + b) (g : Fin m → Fin p),
            fpSum hp0 g = fpAdd (fpSum hp0 (fun t : Fin a => g ⟨t.val, by omega⟩))
                                (fpSum hp0 (fun t : Fin b => g ⟨a + t.val, by omega⟩)) := by
          intro m a b he g; subst he; exact fpSum_fin_add hp0 g
        rw [h1 (r' + 1) k0.val (1 + (r' - k0.val)) hsp f]
        have hmid : fpSum hp0 (fun t : Fin (1 + (r' - k0.val)) => f ⟨k0.val + t.val, by omega⟩) =
            fpAdd (f k0) (fpSum hp0 (fun t : Fin (r' - k0.val) => f ⟨k0.val + 1 + t.val, by omega⟩)) := by
          rw [fpSum_fin_add hp0]
          congr 1
          · simp only [fpSum, fpZero_add]
            exact congrArg f (Fin.ext (Nat.add_zero k0.val))
          · exact fpSum_congr hp0 (fun t => by congr 1; apply Fin.ext; dsimp only; omega)
        rw [hmid, ← fpAdd_assoc, fpAdd_comm (fpSum hp0 (fun t : Fin k0.val => f ⟨t.val, by omega⟩)) (f k0),
            fpAdd_assoc]
        congr 1
        have hsp2 : r' = k0.val + (r' - k0.val) := by have := k0.isLt; omega
        rw [h1 r' k0.val (r' - k0.val) hsp2 (fun t => f (skip t))]
        congr 1
        · exact fpSum_congr hp0 (fun t => by simp [skip, t.isLt])
        · exact fpSum_congr hp0 (fun t => by
            have hnot : ¬ (k0.val + t.val < k0.val) := by omega
            simp only [skip, hnot, ↓reduceIte]
            congr 1; apply Fin.ext; dsimp only; omega)
      -- Now construct rank-r' factorization of I_r:
      -- L' t i := L (skip t) (i.succ) - L k0 (i.succ) * invL0 * L (skip t) 0
      -- R' t j := R (skip t) (j.succ)
      let L' : Fin r' → Vec p r := fun t i =>
        fpSub (L (skip t) i.succ) (fpMul (fpMul (L k0 i.succ) invL0) (L (skip t) ⟨0, Nat.zero_lt_succ r⟩))
      let R' : Fin r' → Vec p r := fun t j => R (skip t) j.succ
      have hIr : HasMatRankLe hp0 (fun (i j : Fin r) => if i = j then fpOne hp.1 else fpZero hp0) r' := by
        refine ⟨L', R', fun i j => ?_⟩
        -- For j.succ ≠ 0: 0 = I(0, j.succ) = L k0 0 * R k0 j.succ + ∑_t L(skip t) 0 * R(skip t) j.succ
        have h0j : fpZero hp0 = fpAdd (fpMul (L k0 ⟨0, Nat.zero_lt_succ r⟩) (R k0 j.succ))
            (fpSum hp0 (fun t : Fin r' => fpMul (L (skip t) ⟨0, Nat.zero_lt_succ r⟩) (R (skip t) j.succ))) := by
          have h := hI ⟨0, Nat.zero_lt_succ r⟩ j.succ
          have hne : (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)) ≠ j.succ := by
            intro he; have := congrArg Fin.val he; simp at this
          simp only [hne, ↓reduceIte] at h
          rw [h, hskip_sum]
        have hRk0 : R k0 j.succ = fpNeg (fpMul invL0
            (fpSum hp0 (fun t : Fin r' => fpMul (L (skip t) ⟨0, Nat.zero_lt_succ r⟩) (R (skip t) j.succ)))) := by
          have ha := congrArg (fpMul invL0) h0j
          rw [fpMul_zero hp0, fpMul_add, ← fpMul_assoc, fpInv_mul hp hk0, fpOne_mul hp.1] at ha
          have hb := congrArg (fpAdd (fpNeg (fpMul invL0 (fpSum hp0 (fun t : Fin r' =>
            fpMul (L (skip t) ⟨0, Nat.zero_lt_succ r⟩) (R (skip t) j.succ)))))) ha
          rw [fpAdd_zero, fpAdd_comm _ (fpAdd _ _), fpAdd_assoc, fpAdd_neg hp0, fpAdd_zero] at hb
          exact hb.symm
        have hij := hI i.succ j.succ
        have heq_ij : (if i = j then fpOne hp.1 else fpZero hp0) =
            (if i.succ = j.succ then fpOne hp.1 else fpZero hp0) := by
          by_cases h : i = j
          · subst h; simp
          · have h' : i.succ ≠ j.succ := fun he => h (Fin.succ_inj.mp he)
            simp [h, h']
        dsimp only at hij ⊢
        rw [heq_ij, hij, hskip_sum, hRk0]
        -- Expand ∑_t L' t i · R' t j
        have hexp : fpSum hp0 (fun t : Fin r' => fpMul (L' t i) (R' t j)) =
            fpSub (fpSum hp0 (fun t : Fin r' => fpMul (L (skip t) i.succ) (R (skip t) j.succ)))
                  (fpMul (fpMul (L k0 i.succ) invL0)
                    (fpSum hp0 (fun t : Fin r' => fpMul (L (skip t) ⟨0, Nat.zero_lt_succ r⟩) (R (skip t) j.succ)))) := by
          unfold L' R'
          rw [← fpSum_mul_left, ← fpSum_sub]
          exact fpSum_congr hp0 (fun t => by rw [fpSub_mul hp0, fpMul_assoc])
        rw [hexp]
        unfold fpSub
        rw [fpMul_neg hp0, ← fpMul_assoc, fpAdd_comm]
      exact Nat.succ_le_succ (ih r' hIr)

/-- Any biorthogonal `r`-witness forces `r ≤ r'` for every rank-`r'` factorization of `M`! -/
theorem biorthogonal_le_rank {p m n r r' : Nat} (hp : IsPrime p) {M : Mat p m n}
    (hbio : HasBiorthogonal hp.1 M r) (hrank : HasMatRankLe (by have := hp.1; omega) M r') :
    r ≤ r' := by
  rcases hbio with ⟨V, Z, hVZ⟩
  have hpull := hasMatRankLe_bilin_pullback (by have := hp.1; omega) hrank V Z
  have heq : (fun i j => bilin (by have := hp.1; omega) M (V i) (Z j)) =
      (fun (i j : Fin r) => if i = j then fpOne hp.1 else fpZero (by have := hp.1; omega)) := by
    funext i j; exact hVZ i j
  rw [heq] at hpull
  exact identity_mat_rank_ge hp r r' hpull

/-- **RANK-1 SCHUR PEELING THEOREM (ZERO-MATHLIB EXACT BIORTHOGONAL DECOMPOSITION):**
    For EVERY prime `p` and EVERY matrix `M : Mat p m n`, there exists `r : Nat` together with
    biorthogonal vectors `V : Fin r → Vec p m`, `Z : Fin r → Vec p n` (`⟨V i, M (Z j)⟩ = δ_{i,j}`)
    such that `M` decomposes EXACTLY as `M i j = ∑_{k < r} (M (Z k))_i · (Mᵀ (V k))_j`! -/
def nonzeroRowCount {p m n : Nat} (hp : 0 < p) (M : Mat p m n) : Nat :=
  ((List.finRange m).filter (fun i => (List.finRange n).any (fun j => M i j != fpZero hp))).length

theorem schur_peel_by_rows {p m n : Nat} (hp : IsPrime p) :
    ∀ (bound : Nat) (M : Mat p m n), nonzeroRowCount (by have := hp.1; omega) M ≤ bound →
      ∃ (r : Nat) (V : Fin r → Vec p m) (Z : Fin r → Vec p n),
        (∀ a b : Fin r, bilin (by have := hp.1; omega) M (V a) (Z b) =
          if a = b then fpOne hp.1 else fpZero (by have := hp.1; omega)) ∧
        (∀ i j, M i j = fpSum (by have := hp.1; omega) (fun k : Fin r =>
          fpMul (matMulVec (by have := hp.1; omega) M (Z k) i)
                (matMulVec (by have := hp.1; omega) (matT M) (V k) j))) := by
  have hp0 : 0 < p := by have := hp.1; omega
  intro bound
  induction bound with
  | zero =>
    intro M hle
    have hzero : ∀ i j, M i j = fpZero hp0 := fun i j =>
      Classical.byContradiction fun hne => by
        have hmem : i ∈ (List.finRange m).filter (fun r => (List.finRange n).any (fun c => M r c != fpZero hp0)) := by
          rw [List.mem_filter]
          refine ⟨List.mem_finRange i, ?_⟩
          rw [List.any_eq_true]
          exact ⟨j, List.mem_finRange j, bne_iff_ne.mpr hne⟩
        have hpos : 0 < nonzeroRowCount hp0 M := List.length_pos_of_mem hmem
        omega
    exact ⟨0, Fin.elim0, Fin.elim0, fun a => Fin.elim0 a, fun i j => by rw [hzero i j]; rfl⟩
  | succ bound ih =>
    intro M hle
    by_cases hallz : ∀ i j, M i j = fpZero hp0
    · exact ⟨0, Fin.elim0, Fin.elim0, fun a => Fin.elim0 a, fun i j => by rw [hallz i j]; rfl⟩
    · -- Find a nonzero entry `(i0, j0)` in `M`
      have hex : ∃ i0 : Fin m, ∃ j0 : Fin n, M i0 j0 ≠ fpZero hp0 :=
        Classical.byContradiction fun hno =>
          hallz fun i j => Classical.byContradiction fun hne => hno ⟨i, j, hne⟩
      rcases hex with ⟨i0, j0, hnz⟩
      let aInv := fpInv (M i0 j0)
      let v0 : Vec p m := vbasis hp.1 i0
      let z0 : Vec p n := vsmul aInv (vbasis hp.1 j0)
      have hv0z0 : bilin hp0 M v0 z0 = fpOne hp.1 := by
        rw [bilin_smul_right, bilin_basis hp.1, fpMul_comm, fpMul_inv hp hnz]
      -- Define rank-1 Schur-peeled matrix `M' i j := M i j - (M z0)_i * (Mᵀ v0)_j`
      let col0 : Vec p m := matMulVec hp0 M z0
      let row0 : Vec p n := matMulVec hp0 (matT M) v0
      have hcol0 : ∀ i, col0 i = fpMul aInv (M i j0) := by
        intro i
        unfold col0 z0 matMulVec vdot vsmul
        rw [fpSum_single hp0 j0 _ (fun j hj => by simp [vbasis, hj, fpMul_zero hp0])]
        simp [vbasis, fpMul_one hp.1, fpMul_comm]
      have hrow0 : ∀ j, row0 j = M i0 j := by
        intro j
        unfold row0 v0 matMulVec matT
        exact vdot_basis_right hp.1 (fun i => M i j) i0
      let M' : Mat p m n := fun i j => fpSub (M i j) (fpMul (col0 i) (row0 j))
      -- Row i0 of M' is identically zero!
      have hM'row0 : ∀ j, M' i0 j = fpZero hp0 := by
        intro j
        unfold M'
        rw [hcol0 i0, hrow0 j, fpInv_mul hp hnz, fpOne_mul hp.1, fpSub_self hp0]
      -- Any row that was zero in M stays zero in M'!
      have hM'pres : ∀ i, (∀ j, M i j = fpZero hp0) → (∀ j, M' i j = fpZero hp0) := by
        intro i hz j
        unfold M'
        rw [hz j, hcol0 i, hz j0, fpMul_zero hp0, fpZero_mul hp0, fpSub_self hp0]
      -- Therefore nonzeroRowCount M' < nonzeroRowCount M ≤ bound + 1!
      have hcnt : nonzeroRowCount hp0 M' ≤ bound := by
        unfold nonzeroRowCount at hle ⊢
        let P : Fin m → Bool := fun i => (List.finRange n).any (fun j => M i j != fpZero hp0)
        let P' : Fin m → Bool := fun i => (List.finRange n).any (fun j => M' i j != fpZero hp0)
        have hsub : ∀ i ∈ (List.finRange m).filter P', i ∈ ((List.finRange m).filter P).erase i0 := by
          intro i hi
          rw [List.mem_filter] at hi
          have hne_i0 : i ≠ i0 := by
            intro heq; subst heq
            rcases List.any_eq_true.mp hi.2 with ⟨j, _, hj⟩
            exact (bne_iff_ne.mp hj) (hM'row0 j)
          rw [List.mem_erase_of_ne hne_i0, List.mem_filter]
          refine ⟨hi.1, ?_⟩
          exact Classical.byContradiction fun hPfalse => by
            have hallM : ∀ j, M i j = fpZero hp0 := fun j =>
              Classical.byContradiction fun hnj =>
                hPfalse (List.any_eq_true.mpr ⟨j, List.mem_finRange j, bne_iff_ne.mpr hnj⟩)
            rcases List.any_eq_true.mp hi.2 with ⟨j, _, hj⟩
            exact (bne_iff_ne.mp hj) (hM'pres i hallM j)
        have hi0_mem : i0 ∈ (List.finRange m).filter P := by
          rw [List.mem_filter]
          exact ⟨List.mem_finRange i0, List.any_eq_true.mpr ⟨j0, List.mem_finRange j0, bne_iff_ne.mpr hnz⟩⟩
        have hnd' : ((List.finRange m).filter P').Nodup :=
          list_nodup_filter P' (List.nodup_finRange m)
        have h1 := list_nodup_len_le hnd' hsub
        have h2 := List.length_erase_of_mem hi0_mem
        have h3 : 0 < ((List.finRange m).filter P).length := List.length_pos_of_mem hi0_mem
        have hle' : ((List.finRange m).filter P).length ≤ bound + 1 := hle
        change ((List.finRange m).filter P').length ≤ bound
        omega
      -- Apply IH to M'!
      obtain ⟨r', V', Z', hbio', hdec'⟩ := ih M' hcnt
      have hbilin_M'_clean : ∀ v w,
          bilin hp0 M' v w = fpSub (bilin hp0 M v w) (fpMul (bilin hp0 M v z0) (bilin hp0 M v0 w)) := by
        intro v w
        have hR : bilin hp0 M v0 w = fpSum hp0 (fun j => fpMul (row0 j) (w j)) := by
          unfold bilin v0
          rw [vdot_basis_left hp.1 i0]
          unfold matMulVec vdot
          exact fpSum_congr hp0 (fun j => by rw [hrow0 j])
        have hL : bilin hp0 M v z0 = fpSum hp0 (fun i => fpMul (v i) (col0 i)) := rfl
        rw [hL, hR]
        unfold bilin vdot matMulVec M'
        rw [← fpSum_mul_right, ← fpSum_sub]
        refine fpSum_congr hp0 (fun i => ?_)
        dsimp only [vdot]
        rw [fpSum_congr hp0 (fun j => fpSub_mul hp0 (M i j) (fpMul (col0 i) (row0 j)) (w j)),
            fpSum_sub hp0, fpMul_sub hp0]
        congr 1
        rw [← fpSum_mul_left, ← fpSum_mul_left]
        exact fpSum_congr hp0 (fun j => by rw [fpMul_assoc, fpMul_assoc])
      -- Now adjust V' and Z' to be M-orthogonal to (v0, z0)!
      let V : Fin (r' + 1) → Vec p m := fun k =>
        if hk : k.val < r' then
          vsub (V' ⟨k.val, hk⟩) (vsmul (bilin hp0 M (V' ⟨k.val, hk⟩) z0) v0)
        else v0
      let Z : Fin (r' + 1) → Vec p n := fun k =>
        if hk : k.val < r' then
          vsub (Z' ⟨k.val, hk⟩) (vsmul (bilin hp0 M v0 (Z' ⟨k.val, hk⟩)) z0)
        else z0
      refine ⟨r' + 1, V, Z, ?_, ?_⟩
      · -- Check biorthogonality ⟨V a, M (Z b)⟩ = δ_{a, b}!
        intro a b
        by_cases ha : a.val < r'
        · by_cases hb : b.val < r'
          · simp only [V, Z, ha, hb, ↓reduceDIte]
            rw [bilin_sub_left, bilin_sub_right, bilin_sub_right,
                bilin_smul_left hp0 M, bilin_smul_left hp0 M,
                bilin_smul_right hp0 M (V' ⟨a.val, ha⟩) (bilin hp0 M v0 (Z' ⟨b.val, hb⟩)) z0,
                bilin_smul_right hp0 M v0 (bilin hp0 M v0 (Z' ⟨b.val, hb⟩)) z0,
                hv0z0, fpMul_one hp.1]
            rw [fpSub_self hp0, fpSub, fpNeg_zero hp0, fpAdd_zero]
            have heq := (hbilin_M'_clean (V' ⟨a.val, ha⟩) (Z' ⟨b.val, hb⟩)).symm
            rw [fpMul_comm (bilin hp0 M v0 (Z' ⟨b.val, hb⟩)) (bilin hp0 M (V' ⟨a.val, ha⟩) z0),
                heq, hbio' ⟨a.val, ha⟩ ⟨b.val, hb⟩]
            by_cases hab : a = b
            · subst hab; simp
            · have hne : (⟨a.val, ha⟩ : Fin r') ≠ ⟨b.val, hb⟩ :=
                fun h => hab (Fin.ext (by have := congrArg Fin.val h; exact this))
              simp [hab, hne]
          · simp only [V, Z, ha, hb, ↓reduceDIte]
            have hne : a ≠ b := fun h => hb (h ▸ ha)
            simp only [hne, ↓reduceIte]
            rw [bilin_sub_left, bilin_smul_left, hv0z0, fpMul_one hp.1, fpSub_self hp0]
        · by_cases hb : b.val < r'
          · simp only [V, Z, ha, hb, ↓reduceDIte]
            have hne : a ≠ b := fun h => ha (h.symm ▸ hb)
            simp only [hne, ↓reduceIte]
            rw [bilin_sub_right, bilin_smul_right, hv0z0, fpMul_one hp.1, fpSub_self hp0]
          · simp only [V, Z, ha, hb, ↓reduceDIte]
            have heq : a = b := Fin.ext (by have := a.isLt; have := b.isLt; omega)
            simp only [heq, ↓reduceIte]
            exact hv0z0
      · -- Check exact rank-(r'+1) decomposition of M!
        intro i j
        simp only [fpSum]
        have hlast : (⟨r', Nat.lt_succ_self r'⟩ : Fin (r' + 1)).val < r' ↔ False := by simp
        have hVlast : V ⟨r', Nat.lt_succ_self r'⟩ = v0 := by simp [V]
        have hZlast : Z ⟨r', Nat.lt_succ_self r'⟩ = z0 := by simp [Z]
        rw [hVlast, hZlast]
        -- For k : Fin r', check (M (Z k.castSucc))_i = (M' (Z' k))_i and (Mᵀ (V k.castSucc))_j = (M'ᵀ (V' k))_j!
        have hMZ : ∀ k : Fin r', matMulVec hp0 M (Z k.castSucc) i = matMulVec hp0 M' (Z' k) i := by
          intro k
          have hk : k.castSucc.val < r' := k.isLt
          have hk_eq : (⟨k.castSucc.val, hk⟩ : Fin r') = k := Fin.ext rfl
          simp only [Z, hk, ↓reduceDIte, hk_eq]
          have h1 : matMulVec hp0 M (vsub (Z' k) (vsmul (bilin hp0 M v0 (Z' k)) z0)) i =
              bilin hp0 M (vbasis hp.1 i) (vsub (Z' k) (vsmul (bilin hp0 M v0 (Z' k)) z0)) := by
            unfold bilin; exact (vdot_basis_left hp.1 i _).symm
          have h2 : matMulVec hp0 M' (Z' k) i = bilin hp0 M' (vbasis hp.1 i) (Z' k) := by
            unfold bilin; exact (vdot_basis_left hp.1 i _).symm
          rw [h1, h2, hbilin_M'_clean, bilin_sub_right, bilin_smul_right, fpMul_comm]
        have hMV : ∀ k : Fin r', matMulVec hp0 (matT M) (V k.castSucc) j = matMulVec hp0 (matT M') (V' k) j := by
          intro k
          have hk : k.castSucc.val < r' := k.isLt
          have hk_eq : (⟨k.castSucc.val, hk⟩ : Fin r') = k := Fin.ext rfl
          simp only [V, hk, ↓reduceDIte, hk_eq]
          have h1 : ∀ (A : Mat p m n) (v : Vec p m), matMulVec hp0 (matT A) v j = bilin hp0 A v (vbasis hp.1 j) := by
            intro A v
            unfold bilin vdot matMulVec matT
            exact fpSum_congr hp0 (fun r => by rw [vdot_basis_right hp.1, fpMul_comm])
          rw [h1 M, h1 M', hbilin_M'_clean, bilin_sub_left, bilin_smul_left]
        rw [fpSum_congr hp0 (fun k : Fin r' => by rw [hMZ k, hMV k]), ← hdec' i j]
        unfold M' col0 row0
        exact (fpSub_add_cancel hp0 (M i j) (fpMul (matMulVec hp0 M z0 i) (matMulVec hp0 (matT M) v0 j))).symm

/-- **EXACT MATRIX RANK EXISTENCE (`∀ p prime, ∀ M : Mat p m n`):**
    Every matrix `M` has a UNIQUE exact rank `r` where BOTH `HasMatRankLe M r` AND `HasBiorthogonal M r`! -/
theorem exists_exact_matRank {p m n : Nat} (hp : IsPrime p) (M : Mat p m n) :
    ∃ r : Nat, HasMatRankLe (by have := hp.1; omega) M r ∧ HasBiorthogonal hp.1 M r := by
  obtain ⟨r, V, Z, hbio, hdec⟩ := schur_peel_by_rows hp m M (by
    unfold nonzeroRowCount
    exact Nat.le_trans (List.length_filter_le _ _) (by simp))
  exact ⟨r, ⟨fun k => matMulVec (by have := hp.1; omega) M (Z k),
             fun k => matMulVec (by have := hp.1; omega) (matT M) (V k), hdec⟩,
         ⟨V, Z, hbio⟩⟩

/-- Canonical exact matrix rank `matRank hp M : Nat` (via `Classical.choose`). -/
noncomputable def matRank {p m n : Nat} (hp : IsPrime p) (M : Mat p m n) : Nat :=
  Classical.choose (exists_exact_matRank hp M)

theorem matRank_hasRankLe {p m n : Nat} (hp : IsPrime p) (M : Mat p m n) :
    HasMatRankLe (by have := hp.1; omega) M (matRank hp M) :=
  (Classical.choose_spec (exists_exact_matRank hp M)).1

theorem matRank_hasBiorthogonal {p m n : Nat} (hp : IsPrime p) (M : Mat p m n) :
    HasBiorthogonal hp.1 M (matRank hp M) :=
  (Classical.choose_spec (exists_exact_matRank hp M)).2

theorem matRank_le_of_hasRankLe {p m n r : Nat} (hp : IsPrime p) {M : Mat p m n}
    (h : HasMatRankLe (by have := hp.1; omega) M r) : matRank hp M ≤ r :=
  biorthogonal_le_rank hp (matRank_hasBiorthogonal hp M) h

theorem matRank_eq_of_both {p m n r : Nat} (hp : IsPrime p) {M : Mat p m n}
    (h1 : HasMatRankLe (by have := hp.1; omega) M r) (h2 : HasBiorthogonal hp.1 M r) :
    matRank hp M = r :=
  Nat.le_antisymm (matRank_le_of_hasRankLe hp h1) (biorthogonal_le_rank hp h2 (matRank_hasRankLe hp M))

theorem matRank_add_le {p m n : Nat} (hp : IsPrime p) (A B : Mat p m n) :
    matRank hp (matAdd A B) ≤ matRank hp A + matRank hp B :=
  matRank_le_of_hasRankLe hp (hasMatRankLe_add (by have := hp.1; omega)
    (matRank_hasRankLe hp A) (matRank_hasRankLe hp B))

theorem matRank_neg_eq {p m n : Nat} (hp : IsPrime p) (A : Mat p m n) :
    matRank hp (fun i j => fpNeg (A i j)) = matRank hp A := by
  apply Nat.le_antisymm
  · exact matRank_le_of_hasRankLe hp (hasMatRankLe_neg (by have := hp.1; omega) (matRank_hasRankLe hp A))
  · have h := matRank_le_of_hasRankLe hp (hasMatRankLe_neg (by have := hp.1; omega)
      (matRank_hasRankLe hp (fun i j => fpNeg (A i j))))
    have hnn : (fun i j => fpNeg (fpNeg (A i j))) = A := by
      funext i j; exact fpNeg_neg (by have := hp.1; omega) (A i j)
    rwa [hnn] at h

theorem matRank_zero {p m n : Nat} (hp : IsPrime p) :
    matRank hp (matZero (p := p) (m := m) (n := n) (by have := hp.1; omega)) = 0 :=
  Nat.eq_zero_of_le_zero (matRank_le_of_hasRankLe hp ((hasMatRankLe_zero_iff _ _).mpr (fun _ _ => rfl)))

theorem matRank_eq_zero_iff {p m n : Nat} (hp : IsPrime p) (M : Mat p m n) :
    matRank hp M = 0 ↔ ∀ i j, M i j = fpZero (by have := hp.1; omega) := by
  constructor
  · intro h
    have hr := matRank_hasRankLe hp M
    rw [h] at hr
    exact (hasMatRankLe_zero_iff _ _).mp hr
  · intro h; exact Nat.eq_zero_of_le_zero (matRank_le_of_hasRankLe hp ((hasMatRankLe_zero_iff _ _).mpr h))

theorem matRank_bilin_pullback_le {p m n a b : Nat} (hp : IsPrime p) (M : Mat p m n)
    (U : Fin a → Vec p m) (W : Fin b → Vec p n) :
    matRank hp (fun i j => bilin (by have := hp.1; omega) M (U i) (W j)) ≤ matRank hp M :=
  matRank_le_of_hasRankLe hp (hasMatRankLe_bilin_pullback _ (matRank_hasRankLe hp M) U W)

/-! ### Part 4: Exact Enumeration of `Vec p n` & Exact Rank-Nullity (`|ker M| · p^{rk M} = p^n`) -/

/-- Exact enumeration of all `p^n` vectors in `Vec p n`. -/
def allVecs (p : Nat) : (n : Nat) → List (Vec p n)
  | 0 => [Fin.elim0]
  | n + 1 =>
      (List.finRange p).flatMap (fun c =>
        (allVecs p n).map (fun v => fun i : Fin (n + 1) =>
          if h : i.val < n then v ⟨i.val, h⟩ else c))

theorem allVecs_length (p n : Nat) : (allVecs p n).length = p ^ n := by
  induction n with
  | zero => simp [allVecs]
  | succ n ih =>
    simp only [allVecs, List.length_flatMap, List.length_map, ih, list_sum_map_const,
               List.length_finRange, Nat.pow_succ, Nat.mul_comm]

theorem mem_allVecs (p n : Nat) (v : Vec p n) : v ∈ allVecs p n := by
  induction n with
  | zero =>
    simp only [allVecs, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ n ih =>
    simp only [allVecs, List.mem_flatMap, List.mem_map]
    refine ⟨v ⟨n, Nat.lt_succ_self n⟩, List.mem_finRange _, fun i : Fin n => v i.castSucc, ih _, ?_⟩
    funext i
    by_cases hi : i.val < n
    · simp only [hi, ↓reduceDIte]; rfl
    · have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
      simp only [hi, ↓reduceDIte]
      rw [heq]

theorem nodup_allVecs (p n : Nat) : (allVecs p n).Nodup := by
  induction n with
  | zero => simp [allVecs]
  | succ n ih =>
    simp only [allVecs]
    refine list_nodup_flatMap (List.nodup_finRange p) (fun c _ => ?_) (fun c1 _ c2 _ hne v hv1 hv2 => ?_)
    · refine list_nodup_map (fun v1 v2 heq => ?_) ih
      funext i
      have h := congrFun heq i.castSucc
      simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte] at h
      exact h
    · rcases List.mem_map.mp hv1 with ⟨u1, _, rfl⟩
      rcases List.mem_map.mp hv2 with ⟨u2, _, heq⟩
      have h := congrFun heq ⟨n, Nat.lt_succ_self n⟩
      simp only [Nat.lt_irrefl, ↓reduceDIte] at h
      exact hne h.symm

/-- Cardinality of a decidable predicate on `Vec p n`. -/
def cardVec {p n : Nat} (P : Vec p n → Bool) : Nat :=
  ((allVecs p n).filter P).length

/-- Decidable kernel test `M w = 0`. -/
def inKerBool {p m n : Nat} (hp : 0 < p) (M : Mat p m n) (w : Vec p n) : Bool :=
  (List.finRange m).all (fun i => matMulVec hp M w i == fpZero hp)

theorem inKerBool_iff {p m n : Nat} (hp : 0 < p) (M : Mat p m n) (w : Vec p n) :
    inKerBool hp M w = true ↔ ∀ i : Fin m, matMulVec hp M w i = fpZero hp := by
  unfold inKerBool
  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]

/-- **EXACT FIBER-COUNTING RANK-NULLITY THEOREM (`|ker M| · p^{rk M} = p^n`):**
    For EVERY prime `p` and EVERY matrix `M : Mat p m n`, the surjective linear map
    `Ψ : 𝔽_p^n → 𝔽_p^r`, `Ψ(w)_k = ⟨V_k, M w⟩` has `ker Ψ = ker M` and every fiber
    `Ψ⁻¹(c)` is a bijection with `ker M` via `w ↦ w + ∑_k c_k Z_k`! -/
theorem ker_card_mul_pow_rank {p m n : Nat} (hp : IsPrime p) (M : Mat p m n) :
    cardVec (inKerBool (by have := hp.1; omega) M) * p ^ (matRank hp M) = p ^ n := by
  have hp0 : 0 < p := by have := hp.1; omega
  let r := matRank hp M
  -- Extract the exact Schur-peeled decomposition (which matches r = matRank hp M!)
  obtain ⟨r0, V, Z, hbio, hdec⟩ := schur_peel_by_rows hp m M (by
    unfold nonzeroRowCount; exact Nat.le_trans (List.length_filter_le _ _) (by simp))
  have hr_eq : r0 = r := (matRank_eq_of_both hp
    ⟨fun k => matMulVec hp0 M (Z k), fun k => matMulVec hp0 (matT M) (V k), hdec⟩
    ⟨V, Z, hbio⟩).symm
  subst hr_eq
  -- Define Ψ : Vec p n → Vec p r by Ψ(w)_k = bilin M (V k) w
  let psi : Vec p n → Vec p r := fun w k => bilin hp0 M (V k) w
  -- Define right inverse lift : Vec p r → Vec p n by lift(c) = ∑_k c_k · Z k
  let lift : Vec p r → Vec p n := fun c j => fpSum hp0 (fun k => fpMul (c k) (Z k j))
  -- Check Ψ(lift c) = c!
  have hpsi_lift : ∀ c : Vec p r, psi (lift c) = c := by
    intro c; funext a
    unfold psi lift
    rw [bilin_eq_double_sum]
    have hpull : fpSum hp0 (fun i => fpSum hp0 (fun j =>
        fpMul (V a i) (fpMul (M i j) (fpSum hp0 (fun k => fpMul (c k) (Z k j)))))) =
        fpSum hp0 (fun k => fpMul (c k) (bilin hp0 M (V a) (Z k))) := by
      have h1 : ∀ i j, fpMul (V a i) (fpMul (M i j) (fpSum hp0 (fun k => fpMul (c k) (Z k j)))) =
          fpSum hp0 (fun k => fpMul (c k) (fpMul (V a i) (fpMul (M i j) (Z k j)))) := by
        intro i j
        rw [← fpSum_mul_left, ← fpSum_mul_left]
        exact fpSum_congr hp0 (fun k => by
          rw [← fpMul_assoc (M i j), fpMul_comm (M i j) (c k), fpMul_assoc (c k),
              ← fpMul_assoc (V a i), fpMul_comm (V a i) (c k), fpMul_assoc (c k)])
      rw [fpSum_congr hp0 (fun i => fpSum_congr hp0 (fun j => h1 i j))]
      rw [fpSum_congr hp0 (fun i => fpSum_comm hp0 _), fpSum_comm hp0]
      refine fpSum_congr hp0 (fun k => ?_)
      rw [bilin_eq_double_sum, ← fpSum_mul_left]
      exact fpSum_congr hp0 (fun i => fpSum_mul_left hp0 (c k) _)
    rw [hpull]
    rw [fpSum_single hp0 a _ (fun k hk => by
      rw [hbio a k]; have hne : a ≠ k := hk.symm; simp [hne, fpMul_zero hp0])]
    rw [hbio a a]; simp [fpMul_one hp.1]
  -- Check Ψ(w) = 0 ↔ w ∈ ker M!
  have hker_iff : ∀ w : Vec p n, psi w = vzero hp0 ↔ inKerBool hp0 M w = true := by
    intro w
    rw [inKerBool_iff]
    constructor
    · intro hpsi i
      unfold matMulVec vdot
      have hexp : fpSum hp0 (fun j => fpMul (M i j) (w j)) =
          fpSum hp0 (fun k => fpMul (matMulVec hp0 M (Z k) i) (psi w k)) := by
        have h1 : ∀ j, fpMul (M i j) (w j) =
            fpSum hp0 (fun k => fpMul (matMulVec hp0 M (Z k) i)
              (fpMul (matMulVec hp0 (matT M) (V k) j) (w j))) := by
          intro j
          rw [hdec i j, ← fpSum_mul_right]
          exact fpSum_congr hp0 (fun k => fpMul_assoc ..)
        rw [fpSum_congr hp0 h1, fpSum_comm hp0]
        refine fpSum_congr hp0 (fun k => ?_)
        rw [fpSum_mul_left]
        congr 1
        unfold psi bilin vdot matMulVec matT
        dsimp only [vdot]
        have h2 : ∀ j, fpMul (fpSum hp0 (fun i' => fpMul (M i' j) (V k i'))) (w j) =
            fpSum hp0 (fun i' => fpMul (V k i') (fpMul (M i' j) (w j))) := by
          intro j; rw [← fpSum_mul_right]
          exact fpSum_congr hp0 (fun i' => by rw [fpMul_comm (M i' j) (V k i'), fpMul_assoc])
        rw [fpSum_congr hp0 h2, fpSum_comm hp0]
        exact fpSum_congr hp0 (fun i' => fpSum_mul_left hp0 (V k i') _)
      rw [hexp]
      rw [fpSum_congr hp0 (g := fun _ => fpZero hp0) (fun k => by
        rw [hpsi]; exact fpMul_zero hp0 _)]
      exact fpSum_zero hp0 _
    · intro hMw; funext k
      unfold psi bilin vdot vzero
      rw [fpSum_congr hp0 (g := fun _ => fpZero hp0) (fun i => by rw [hMw i, fpMul_zero hp0])]
      exact fpSum_zero hp0 _
  -- Check Ψ is additive: Ψ(u + w) = Ψ(u) + Ψ(w)
  have hpsi_add : ∀ u w, psi (vadd u w) = vadd (psi u) (psi w) := by
    intro u w; funext k; exact bilin_add_right hp0 M (V k) u w
  have hpsi_sub : ∀ u w, psi (vsub u w) = vsub (psi u) (psi w) := by
    intro u w; funext k; exact bilin_sub_right hp0 M (V k) u w
  -- Bijection `(ker M) × Vec p r ↔ Vec p n` via `(u, c) ↦ vadd u (lift c)`!
  let kerList := (allVecs p n).filter (inKerBool hp0 M)
  let prodList := kerList.flatMap (fun u => (allVecs p r).map (fun c => vadd u (lift c)))
  have hprod_len : prodList.length = cardVec (inKerBool hp0 M) * p ^ r := by
    simp only [prodList, kerList, cardVec, List.length_flatMap, List.length_map,
               allVecs_length, list_sum_map_const]
  have hprod_nd : prodList.Nodup := by
    refine list_nodup_flatMap (list_nodup_filter _ (nodup_allVecs p n)) (fun u _ => ?_) (fun u1 hu1 u2 hu2 hne w hw1 hw2 => ?_)
    · refine list_nodup_map (fun c1 c2 heq => ?_) (nodup_allVecs p r)
      have h1 := congrArg psi heq
      rw [hpsi_add, hpsi_add, hpsi_lift, hpsi_lift] at h1
      funext k
      have hk := congrFun h1 k
      unfold vadd at hk
      have hk2 := congrArg (fun x => fpSub x (psi u k)) hk
      rw [fpAdd_comm (psi u k) (c1 k), fpAdd_sub_cancel hp0,
          fpAdd_comm (psi u k) (c2 k), fpAdd_sub_cancel hp0] at hk2
      exact hk2
    · rcases List.mem_map.mp hw1 with ⟨c1, _, rfl⟩
      rcases List.mem_map.mp hw2 with ⟨c2, _, heq⟩
      have hpu1 : psi u1 = vzero hp0 := (hker_iff u1).mpr (List.mem_filter.mp hu1).2
      have hpu2 : psi u2 = vzero hp0 := (hker_iff u2).mpr (List.mem_filter.mp hu2).2
      have hc : c1 = c2 := by
        have h := congrArg psi heq
        rw [hpsi_add, hpsi_add, hpu1, hpu2, hpsi_lift, hpsi_lift] at h
        funext k; have hk := congrFun h k; unfold vadd vzero at hk
        rw [fpZero_add hp0, fpZero_add hp0] at hk; exact hk.symm
      subst hc
      apply hne; funext j
      have hj := congrFun heq j; unfold vadd at hj
      have hj2 := congrArg (fun x => fpSub x (lift c1 j)) hj
      rw [fpAdd_sub_cancel hp0, fpAdd_sub_cancel hp0] at hj2; exact hj2.symm
  have hprod_all : ∀ w : Vec p n, w ∈ prodList := by
    intro w
    let c := psi w
    let u := vsub w (lift c)
    have hu_ker : inKerBool hp0 M u = true := by
      rw [← hker_iff]
      dsimp only [u]; rw [hpsi_sub, hpsi_lift]
      funext k; exact fpSub_self hp0 (c k)
    have hwu : vadd u (lift c) = w := by
      funext j; exact fpSub_add_cancel hp0 (w j) (lift c j)
    rw [← hwu]
    refine List.mem_flatMap.mpr ⟨u, List.mem_filter.mpr ⟨mem_allVecs p n u, hu_ker⟩,
      List.mem_map.mpr ⟨c, mem_allVecs p r c, rfl⟩⟩
  have hlen1 : prodList.length ≤ (allVecs p n).length :=
    list_nodup_len_le hprod_nd (fun w _ => mem_allVecs p n w)
  have hlen2 : (allVecs p n).length ≤ prodList.length :=
    list_nodup_len_le (nodup_allVecs p n) (fun w _ => hprod_all w)
  rw [hprod_len, allVecs_length] at hlen1 hlen2
  change cardVec (inKerBool hp0 M) * p ^ r = p ^ n
  omega

/-- **CROWN COROLLARY 1 (`d = 2` EXACT BILINEAR FOUR-WAY RANK COLLAPSE):**
    For EVERY prime `p`, EVERY `m n`, and EVERY bilinear form `M : Mat p m n`,
    the exact bias denominator `p^n / |ker M|` equals `p^{matRank M}` — i.e.,
    analytic rank, matrix rank, slice rank, and partition rank coincide identically! -/
theorem bilinear_four_way_rank_collapse {p m n : Nat} (hp : IsPrime p) (M : Mat p m n) :
    cardVec (inKerBool (by have := hp.1; omega) M) * p ^ (matRank hp M) = p ^ n ∧
    HasMatRankLe (by have := hp.1; omega) M (matRank hp M) ∧
    (∀ r' < matRank hp M, ¬ HasMatRankLe (by have := hp.1; omega) M r') := by
  refine ⟨ker_card_mul_pow_rank hp M, matRank_hasRankLe hp M, fun r' hlt hr' => ?_⟩
  have := matRank_le_of_hasRankLe hp hr'
  omega

/-! ### Part 5: Trilinear Forms (`3`-Tensors), Slice/Partition Rank, & Lampert Lemmas 2.1 & 2.2 -/

/-- A trilinear form (3-tensor) `T : 𝔽_p^{n₁} × 𝔽_p^{n₂} × 𝔽_p^{n₃} → 𝔽_p`,
    represented by its coordinate tensor `T : Fin n₁ → Fin n₂ → Fin n₃ → Fin p`. -/
abbrev Tensor3 (p n1 n2 n3 : Nat) := Fin n1 → Fin n2 → Fin n3 → Fin p

/-- Coordinate evaluation `evalT3 T u v w = ∑_{i,j,k} T i j k · u_i · v_j · w_k`. -/
def evalT3 {p n1 n2 n3 : Nat} (hp : 0 < p) (T : Tensor3 p n1 n2 n3)
    (u : Vec p n1) (v : Vec p n2) (w : Vec p n3) : Fin p :=
  fpSum hp (fun i => fpSum hp (fun j => fpSum hp (fun k =>
    fpMul (T i j k) (fpMul (u i) (fpMul (v j) (w k))))))

/-- Fixing the `U`-coordinate `u ∈ 𝔽_p^{n₁}` gives the bilinear slice matrix `sliceU T u : Mat p n2 n3`. -/
def sliceU {p n1 n2 n3 : Nat} (hp : 0 < p) (T : Tensor3 p n1 n2 n3) (u : Vec p n1) : Mat p n2 n3 :=
  fun j k => fpSum hp (fun i => fpMul (T i j k) (u i))

/-- Fixing the `V`-coordinate `v ∈ 𝔽_p^{n₂}` gives the bilinear slice matrix `sliceV T v : Mat p n1 n3`. -/
def sliceV {p n1 n2 n3 : Nat} (hp : 0 < p) (T : Tensor3 p n1 n2 n3) (v : Vec p n2) : Mat p n1 n3 :=
  fun i k => fpSum hp (fun j => fpMul (T i j k) (v j))

theorem sliceU_zero {p n1 n2 n3 : Nat} (hp : 0 < p) (T : Tensor3 p n1 n2 n3) :
    sliceU hp T (vzero hp) = matZero hp := by
  funext j k; unfold sliceU vzero matZero
  rw [fpSum_congr hp (g := fun _ => fpZero hp) (fun i => fpMul_zero hp _), fpSum_zero]

theorem sliceU_add {p n1 n2 n3 : Nat} (hp : 0 < p) (T : Tensor3 p n1 n2 n3) (u1 u2 : Vec p n1) :
    sliceU hp T (vadd u1 u2) = matAdd (sliceU hp T u1) (sliceU hp T u2) := by
  funext j k; unfold sliceU matAdd vadd
  rw [← fpSum_add]
  exact fpSum_congr hp (fun i => fpMul_add ..)

theorem sliceU_smul {p n1 n2 n3 : Nat} (hp : 0 < p) (T : Tensor3 p n1 n2 n3) (c : Fin p) (u : Vec p n1) :
    sliceU hp T (vsmul c u) = matSmul c (sliceU hp T u) := by
  funext j k; unfold sliceU matSmul vsmul
  rw [← fpSum_mul_left]
  exact fpSum_congr hp (fun i => by rw [← fpMul_assoc, fpMul_comm (T i j k) c, fpMul_assoc])

theorem evalT3_eq_bilin_sliceU {p n1 n2 n3 : Nat} (hp : 0 < p) (T : Tensor3 p n1 n2 n3)
    (u : Vec p n1) (v : Vec p n2) (w : Vec p n3) :
    evalT3 hp T u v w = bilin hp (sliceU hp T u) v w := by
  rw [bilin_eq_double_sum]
  unfold evalT3 sliceU
  rw [fpSum_comm hp]
  refine fpSum_congr hp (fun j => ?_)
  rw [fpSum_comm hp]
  refine fpSum_congr hp (fun k => ?_)
  rw [← fpSum_mul_right, ← fpSum_mul_left]
  exact fpSum_congr hp (fun i => by
    calc fpMul (T i j k) (fpMul (u i) (fpMul (v j) (w k)))
        = fpMul (fpMul (T i j k) (u i)) (fpMul (v j) (w k)) := (fpMul_assoc ..).symm
      _ = fpMul (fpMul (v j) (w k)) (fpMul (T i j k) (u i)) := fpMul_comm ..
      _ = fpMul (v j) (fpMul (w k) (fpMul (T i j k) (u i))) := fpMul_assoc ..
      _ = fpMul (v j) (fpMul (fpMul (T i j k) (u i)) (w k)) := by rw [fpMul_comm (w k)])

/-- Exact slice-rank / partition-rank `≤ s` decomposition for a 3-tensor `T`:
    `T` splits into `a` `U`-slices `α(u)·B(v,w)`, `b` `V`-slices `β(v)·C(u,w)`, and
    `c` `W`-slices `γ(w)·D(u,v)` with `a + b + c ≤ s`!
    *(For `d = 3`, slice rank and partition rank coincide identically!)* -/
def HasSliceRankLe {p n1 n2 n3 : Nat} (hp : 0 < p) (T : Tensor3 p n1 n2 n3) (s : Nat) : Prop :=
  ∃ (a b c : Nat), a + b + c ≤ s ∧
    ∃ (α : Fin a → Vec p n1) (B : Fin a → Mat p n2 n3)
      (β : Fin b → Vec p n2) (C : Fin b → Mat p n1 n3)
      (γ : Fin c → Vec p n3) (D : Fin c → Mat p n1 n2),
      ∀ u v w,
        evalT3 hp T u v w =
          fpAdd (fpAdd (fpSum hp (fun idx : Fin a => fpMul (vdot hp (α idx) u) (bilin hp (B idx) v w)))
                       (fpSum hp (fun idx : Fin b => fpMul (vdot hp (β idx) v) (bilin hp (C idx) u w))))
                (fpSum hp (fun idx : Fin c => fpMul (vdot hp (γ idx) w) (bilin hp (D idx) u v)))

/-- Zero set `Z(T) = {(u, v) ∈ 𝔽_p^{n₁} × 𝔽_p^{n₂} : ∀ w, T(u, v, w) = 0}`:
    equivalently `u ∈ ker(sliceV T v)` ↔ `v ∈ ker(sliceU T u)`! -/
def inZeroSetBool {p n1 n2 n3 : Nat} (hp : 0 < p) (T : Tensor3 p n1 n2 n3)
    (u : Vec p n1) (v : Vec p n2) : Bool :=
  (List.finRange n3).all (fun k =>
    fpSum hp (fun i => fpSum hp (fun j => fpMul (T i j k) (fpMul (u i) (v j)))) == fpZero hp)

theorem inZeroSet_iff_ker_sliceU {p n1 n2 n3 : Nat} (hp : 0 < p) (T : Tensor3 p n1 n2 n3)
    (u : Vec p n1) (v : Vec p n2) :
    inZeroSetBool hp T u v = inKerBool hp (matT (sliceU hp T u)) v := by
  unfold inZeroSetBool inKerBool
  congr 1; funext k; congr 1
  unfold matMulVec matT sliceU vdot
  rw [fpSum_comm hp]
  refine fpSum_congr hp (fun j => ?_)
  rw [← fpSum_mul_right]
  exact fpSum_congr hp (fun i => (fpMul_assoc ..).symm)

theorem inZeroSet_iff_ker_sliceV {p n1 n2 n3 : Nat} (hp : 0 < p) (T : Tensor3 p n1 n2 n3)
    (u : Vec p n1) (v : Vec p n2) :
    inZeroSetBool hp T u v = inKerBool hp (matT (sliceV hp T v)) u := by
  unfold inZeroSetBool inKerBool
  congr 1; funext k; congr 1
  unfold matMulVec matT sliceV vdot
  refine fpSum_congr hp (fun i => ?_)
  rw [← fpSum_mul_right]
  exact fpSum_congr hp (fun j => by rw [fpMul_assoc, fpMul_comm (v j) (u i)])

/-- Exact cardinality `|Z(T)|` as a natural number. -/
def zeroSetCard {p n1 n2 n3 : Nat} (hp : 0 < p) (T : Tensor3 p n1 n2 n3) : Nat :=
  ((allVecs p n1).map (fun u =>
    ((allVecs p n2).filter (fun v => inZeroSetBool hp T u v)).length)).sum

theorem zeroSetCard_comm {p n1 n2 n3 : Nat} (hp : 0 < p) (T : Tensor3 p n1 n2 n3) :
    zeroSetCard hp T =
      ((allVecs p n2).map (fun v =>
        ((allVecs p n1).filter (fun u => inZeroSetBool hp T u v)).length)).sum := by
  unfold zeroSetCard
  have hsum_comm : ∀ {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Nat),
      (l1.map (fun a => (l2.map (f a)).sum)).sum = (l2.map (fun b => (l1.map (fun a => f a b)).sum)).sum := by
    intro α β l1 l2 f
    induction l1 with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      induction l2 with
      | nil => rfl
      | cons b bs ihb => simp only [List.map_cons, List.sum_cons, ← ihb, Nat.zero_add]
    | cons a as iha =>
      simp only [List.map_cons, List.sum_cons, iha]
      clear iha
      induction l2 with
      | nil => simp
      | cons b bs ihb => simp only [List.map_cons, List.sum_cons]; omega
  have hfilt : ∀ {α : Type} (l : List α) (P : α → Bool),
      (l.filter P).length = (l.map (fun x => if P x then 1 else 0)).sum := by
    intro α l P
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases P x <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, ih] <;> omega
  simp only [hfilt]
  exact hsum_comm (allVecs p n1) (allVecs p n2) (fun u v => if inZeroSetBool hp T u v then 1 else 0)

theorem matRank_transpose_eq {p m n : Nat} (hp : IsPrime p) (M : Mat p m n) :
    matRank hp (matT M) = matRank hp M := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hT_le : ∀ {a b : Nat} (A : Mat p a b), matRank hp (matT A) ≤ matRank hp A := by
    intro a b A
    apply matRank_le_of_hasRankLe hp
    rcases matRank_hasRankLe hp A with ⟨L, R, hA⟩
    refine ⟨R, L, fun j i => ?_⟩
    unfold matT; rw [hA i j]
    exact fpSum_congr hp0 (fun k => fpMul_comm _ _)
  exact Nat.le_antisymm (hT_le M) (hT_le (matT M))

/-- **LAMPERT (2025, DISCRETE ANALYSIS 2025:25) LEMMA 2.1 (ZERO-COMPLEX, LOG-FREE, `∀ p ≥ 2`):**
    Exact dual rank-weighted zero-set identities:
      `∑_{u ∈ U} |ker(T[u])| · p^{rk(T[u])} = p^{n₁ + n₂}` AND
      `∑_{v ∈ V} |ker(T⟨v⟩)| · p^{rk(T⟨v⟩)} = p^{n₁ + n₂}`! -/
theorem lampert_lemma_2_1 {p n1 n2 n3 : Nat} (hp : IsPrime p) (T : Tensor3 p n1 n2 n3) :
    ((allVecs p n1).map (fun u =>
      ((allVecs p n2).filter (fun v => inZeroSetBool (by have := hp.1; omega) T u v)).length *
        p ^ (matRank hp (sliceU (by have := hp.1; omega) T u)))).sum = p ^ (n1 + n2) ∧
    ((allVecs p n2).map (fun v =>
      ((allVecs p n1).filter (fun u => inZeroSetBool (by have := hp.1; omega) T u v)).length *
        p ^ (matRank hp (sliceV (by have := hp.1; omega) T v)))).sum = p ^ (n1 + n2) := by
  have hp0 : 0 < p := by have := hp.1; omega
  constructor
  · have hterm : ∀ u : Vec p n1,
        ((allVecs p n2).filter (fun v => inZeroSetBool hp0 T u v)).length *
          p ^ (matRank hp (sliceU hp0 T u)) = p ^ n2 := by
      intro u
      have hf : (fun v => inZeroSetBool hp0 T u v) = inKerBool hp0 (matT (sliceU hp0 T u)) :=
        funext (fun v => inZeroSet_iff_ker_sliceU hp0 T u v)
      rw [hf, ← matRank_transpose_eq hp (sliceU hp0 T u)]
      exact ker_card_mul_pow_rank hp (matT (sliceU hp0 T u))
    have hmap : (allVecs p n1).map (fun u =>
        ((allVecs p n2).filter (fun v => inZeroSetBool hp0 T u v)).length *
          p ^ (matRank hp (sliceU hp0 T u))) = (allVecs p n1).map (fun _ => p ^ n2) :=
      List.map_congr_left (fun u _ => hterm u)
    rw [hmap, list_sum_map_const, allVecs_length, ← Nat.pow_add]
  · have hterm : ∀ v : Vec p n2,
        ((allVecs p n1).filter (fun u => inZeroSetBool hp0 T u v)).length *
          p ^ (matRank hp (sliceV hp0 T v)) = p ^ n1 := by
      intro v
      have hf : (fun u => inZeroSetBool hp0 T u v) = inKerBool hp0 (matT (sliceV hp0 T v)) :=
        funext (fun u => inZeroSet_iff_ker_sliceV hp0 T u v)
      rw [hf, ← matRank_transpose_eq hp (sliceV hp0 T v)]
      exact ker_card_mul_pow_rank hp (matT (sliceV hp0 T v))
    have hmap : (allVecs p n2).map (fun v =>
        ((allVecs p n1).filter (fun u => inZeroSetBool hp0 T u v)).length *
          p ^ (matRank hp (sliceV hp0 T v))) = (allVecs p n2).map (fun _ => p ^ n1) :=
      List.map_congr_left (fun v _ => hterm v)
    rw [hmap, list_sum_map_const, allVecs_length,
        Nat.mul_comm, ← Nat.pow_add]

/-- Discrete weighted pigeonhole: if `∑_{x ∈ L} f(x) ≤ ∑_{x ∈ L} g(x)` and `L ≠ []`,
    there exists `x ∈ L` with `f(x) ≤ g(x)`. -/
theorem list_sum_le_exists {α : Type} (L : List α) (f g : α → Nat)
    (hne : L ≠ []) (hle : (L.map f).sum ≤ (L.map g).sum) :
    ∃ x ∈ L, f x ≤ g x := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons] at hle
    by_cases ha : f a ≤ g a
    · exact ⟨a, List.mem_cons_self .., ha⟩
    · cases t with
      | nil => simp at hle; omega
      | cons b bs =>
        obtain ⟨x, hx, hfx⟩ := ih (List.cons_ne_nil b bs) (by omega)
        exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

/-- **LAMPERT (2025, DISCRETE ANALYSIS 2025:25) LEMMA 2.2 (TIGHTENED TO `codim ≤ r` FOR ALL `p ≥ 2`!):**
    If `p^{n₁ + n₂} ≤ p^r · |Z(T)|`, there exists `v₀ ∈ 𝔽_p^{n₂}` such that the linear subspace
    `U' = ker(T⟨v₀⟩) ≤ 𝔽_p^{n₁}` satisfies BOTH:
      1. `matRank hp (sliceV T v₀) ≤ r` (strictly tighter than `r + 1` even for `p = 2`!), AND
      2. `∑_{u ∈ U'} p^{matRank hp (sliceU T u)} < 2 · p^r · |U'|`! -/
theorem lampert_lemma_2_2 {p n1 n2 n3 r : Nat} (hp : IsPrime p) (T : Tensor3 p n1 n2 n3)
    (hbias : p ^ (n1 + n2) ≤ p ^ r * zeroSetCard (by have := hp.1; omega) T) :
    ∃ v0 : Vec p n2,
      matRank hp (sliceV (by have := hp.1; omega) T v0) ≤ r ∧
      (((allVecs p n1).filter (fun u => inZeroSetBool (by have := hp.1; omega) T u v0)).map
        (fun u => p ^ (matRank hp (sliceU (by have := hp.1; omega) T u)))).sum
        < 2 * p ^ r * ((allVecs p n1).filter (fun u => inZeroSetBool (by have := hp.1; omega) T u v0)).length := by
  have hp0 : 0 < p := by have := hp.1; omega
  have ⟨hL1, hL2⟩ := lampert_lemma_2_1 hp T
  -- Rewrite hL1 grouped by v ∈ allVecs p n2!
  have hsum_comm : ∀ {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Nat),
      (l1.map (fun a => (l2.map (f a)).sum)).sum = (l2.map (fun b => (l1.map (fun a => f a b)).sum)).sum := by
    intro α β l1 l2 f
    induction l1 with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      induction l2 with | nil => rfl | cons b bs ihb => simp only [List.map_cons, List.sum_cons, ← ihb, Nat.zero_add]
    | cons a as iha =>
      simp only [List.map_cons, List.sum_cons, iha]; clear iha
      induction l2 with | nil => simp | cons b bs ihb => simp only [List.map_cons, List.sum_cons]; omega
  have hfilt_w : ∀ {α : Type} (l : List α) (P : α → Bool) (w : α → Nat),
      ((l.filter P).map w).sum = (l.map (fun x => if P x then w x else 0)).sum := by
    intro α l P w
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases P x <;> simp [ih]
  have hfilt_c : ∀ {α : Type} (l : List α) (P : α → Bool) (c : Nat),
      (l.filter P).length * c = (l.map (fun x => if P x then c else 0)).sum := by
    intro α l P c
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases P x <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul, ih] <;> omega
  have hL1_swap :
      ((allVecs p n2).map (fun v =>
        (((allVecs p n1).filter (fun u => inZeroSetBool hp0 T u v)).map
          (fun u => p ^ (matRank hp (sliceU hp0 T u)))).sum)).sum = p ^ (n1 + n2) := by
    simp only [hfilt_w]
    rw [← hsum_comm]
    have heq : (allVecs p n1).map (fun u =>
        ((allVecs p n2).map (fun v => if inZeroSetBool hp0 T u v then p ^ (matRank hp (sliceU hp0 T u)) else 0)).sum) =
        (allVecs p n1).map (fun u =>
          ((allVecs p n2).filter (fun v => inZeroSetBool hp0 T u v)).length * p ^ (matRank hp (sliceU hp0 T u))) :=
      List.map_congr_left (fun u _ => (hfilt_c _ _ _).symm)
    rw [heq]; exact hL1
  -- Combine hL1_swap + hL2 ≤ 2 * p^r * zeroSetCard!
  let Uv : Vec p n2 → List (Vec p n1) := fun v =>
    (allVecs p n1).filter (fun u => inZeroSetBool hp0 T u v)
  let f : Vec p n2 → Nat := fun v =>
    (Uv v).length * p ^ (matRank hp (sliceV hp0 T v)) +
    ((Uv v).map (fun u => p ^ (matRank hp (sliceU hp0 T u)))).sum
  let g : Vec p n2 → Nat := fun v => 2 * p ^ r * (Uv v).length
  have hsum_add : ∀ {α : Type} (l : List α) (a b : α → Nat),
      (l.map (fun x => a x + b x)).sum = (l.map a).sum + (l.map b).sum := by
    intro α l a b
    induction l with | nil => simp | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  have hsum_mul : ∀ {α : Type} (l : List α) (c : Nat) (a : α → Nat),
      (l.map (fun x => c * a x)).sum = c * (l.map a).sum := by
    intro α l c a
    induction l with | nil => simp | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
  have hf_sum : ((allVecs p n2).map f).sum = 2 * p ^ (n1 + n2) := by
    dsimp only [f, Uv]; rw [hsum_add, hL2, hL1_swap]; omega
  have hg_sum : ((allVecs p n2).map g).sum = 2 * p ^ r * zeroSetCard hp0 T := by
    dsimp only [g, Uv]; rw [hsum_mul, zeroSetCard_comm hp0 T]
  have hne : allVecs p n2 ≠ [] := by
    intro hnil
    have hlen := allVecs_length p n2
    rw [hnil] at hlen; simp at hlen
    have : 0 < p ^ n2 := Nat.pow_pos hp0
    omega
  obtain ⟨v0, _, hv0⟩ := list_sum_le_exists (allVecs p n2) f g hne (by
    rw [hf_sum, hg_sum, Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 hbias)
  refine ⟨v0, ?_, ?_⟩
  · -- First show `vzero ∈ Uv v0`, so both `|Uv v0| ≥ 1` and `∑_{u ∈ Uv v0} p^{rk} ≥ 1`!
    have hz_mem : vzero hp0 ∈ Uv v0 := by
      refine List.mem_filter.mpr ⟨mem_allVecs p n1 (vzero hp0), ?_⟩
      unfold inZeroSetBool
      rw [List.all_eq_true]
      intro k _
      simp only [beq_iff_eq, vzero]
      rw [fpSum_congr hp0 (g := fun _ => fpZero hp0) (fun i => by
        rw [fpSum_congr hp0 (g := fun _ => fpZero hp0) (fun j => by
          rw [fpZero_mul hp0, fpMul_zero hp0]), fpSum_zero]), fpSum_zero]
    have hsum_pos : 1 ≤ ((Uv v0).map (fun u => p ^ (matRank hp (sliceU hp0 T u)))).sum := by
      have hmem_map : p ^ (matRank hp (sliceU hp0 T (vzero hp0))) ∈
          (Uv v0).map (fun u => p ^ (matRank hp (sliceU hp0 T u))) := List.mem_map_of_mem hz_mem
      have hge := list_le_sum_of_mem hmem_map
      have hp1 : 1 ≤ p ^ (matRank hp (sliceU hp0 T (vzero hp0))) := Nat.pow_pos hp0
      omega
    have hlen_pos : 0 < (Uv v0).length := List.length_pos_of_mem hz_mem
    dsimp only [f, g] at hv0
    have hlt_pow : p ^ (matRank hp (sliceV hp0 T v0)) < 2 * p ^ r := by
      have hmul : (Uv v0).length * p ^ (matRank hp (sliceV hp0 T v0)) < (Uv v0).length * (2 * p ^ r) := by
        rw [Nat.mul_comm (Uv v0).length (2 * p ^ r)]; omega
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h2le : 2 * p ^ r ≤ p ^ (r + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm 2 (p ^ r)]; exact Nat.mul_le_mul_left (p ^ r) hp.1
    have hlt_pow2 : p ^ (matRank hp (sliceV hp0 T v0)) < p ^ (r + 1) := Nat.lt_of_lt_of_le hlt_pow h2le
    exact Classical.byContradiction fun hgt => by
      have hge : r + 1 ≤ matRank hp (sliceV hp0 T v0) := by omega
      have hpow_ge : p ^ (r + 1) ≤ p ^ (matRank hp (sliceV hp0 T v0)) :=
        Nat.pow_le_pow_right hp0 hge
      omega
  · have hz_mem : vzero hp0 ∈ Uv v0 := by
      refine List.mem_filter.mpr ⟨mem_allVecs p n1 (vzero hp0), ?_⟩
      unfold inZeroSetBool; rw [List.all_eq_true]; intro k _; simp only [beq_iff_eq, vzero]
      rw [fpSum_congr hp0 (g := fun _ => fpZero hp0) (fun i => by
        rw [fpSum_congr hp0 (g := fun _ => fpZero hp0) (fun j => by
          rw [fpZero_mul hp0, fpMul_zero hp0]), fpSum_zero]), fpSum_zero]
    have hlen_pos : 0 < (Uv v0).length := List.length_pos_of_mem hz_mem
    have hterm_pos : 0 < (Uv v0).length * p ^ (matRank hp (sliceV hp0 T v0)) :=
      Nat.mul_pos hlen_pos (Nat.pow_pos hp0)
    dsimp only [f, g] at hv0
    change ((Uv v0).map (fun u => p ^ (matRank hp (sliceU hp0 T u)))).sum < 2 * p ^ r * (Uv v0).length
    omega

/-- **ADDITIVE COVER `G + G = U'` (ALL PRIMES `p ≥ 2`!):**
    From Lampert Lemma 2.2 on the linear subspace `U' = ker(T⟨v₀⟩)`, EVERY SINGLE `x ∈ U'`
    satisfies `matRank(T[x]) ≤ 2r + 2` for every odd prime `p ≥ 3`, and `≤ 2r + 4` for `p = 2`! -/
theorem lampert_subspace_uniform_rank_ceiling {p n1 n2 n3 r : Nat} (hp : IsPrime p)
    (T : Tensor3 p n1 n2 n3) (v0 : Vec p n2)
    (htail : (((allVecs p n1).filter (fun u => inZeroSetBool (by have := hp.1; omega) T u v0)).map
      (fun u => p ^ (matRank hp (sliceU (by have := hp.1; omega) T u)))).sum
      < 2 * p ^ r * ((allVecs p n1).filter (fun u => inZeroSetBool (by have := hp.1; omega) T u v0)).length) :
    let t := if 3 ≤ p then r + 1 else r + 2
    ∀ x : Vec p n1, inZeroSetBool (by have := hp.1; omega) T x v0 = true →
      matRank hp (sliceU (by have := hp.1; omega) T x) ≤ 2 * t := by
  have hp0 : 0 < p := by have := hp.1; omega
  intro t x hx
  let U' := (allVecs p n1).filter (fun u => inZeroSetBool hp0 T u v0)
  -- Define bad set B = {u ∈ U' : rk(T[u]) ≥ t + 1} and good set G = {u ∈ U' : rk(T[u]) ≤ t}
  let isGood : Vec p n1 → Bool := fun u => decide (matRank hp (sliceU hp0 T u) ≤ t)
  let G := U'.filter isGood
  let B := U'.filter (fun u => !isGood u)
  -- Bound |B| * p^{t+1} ≤ ∑_{u ∈ U'} p^{rk(T[u])} < 2 * p^r * |U'|
  have hB_pow : B.length * p ^ (t + 1) ≤ (U'.map (fun u => p ^ (matRank hp (sliceU hp0 T u)))).sum := by
    have haux : ∀ (L : List (Vec p n1)),
        (L.filter (fun u => !isGood u)).length * p ^ (t + 1) ≤
          (L.map (fun u => p ^ (matRank hp (sliceU hp0 T u)))).sum := by
      intro L
      induction L with
      | nil => simp
      | cons u us ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        cases hgu : isGood u with
        | true => simp; omega
        | false =>
          simp only [Bool.not_false, ↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul]
          have hgt : t + 1 ≤ matRank hp (sliceU hp0 T u) := by
            unfold isGood at hgu; simp only [decide_eq_false_iff_not] at hgu; omega
          have hpow : p ^ (t + 1) ≤ p ^ (matRank hp (sliceU hp0 T u)) := Nat.pow_le_pow_right hp0 hgt
          omega
    exact haux U'
  -- Show 2 * |B| < |U'| because 4 ≤ p^{t + 1 - r} (p ≥ 3 ⇒ p^2 ≥ 9; p = 2 ⇒ 2^3 = 8 > 4)!
  have h2B_lt : 2 * B.length < U'.length := by
    have h4 : 4 * p ^ r ≤ p ^ (t + 1) := by
      by_cases hp3 : 3 ≤ p
      · have ht : t + 1 = r + 2 := by dsimp only [t]; simp [hp3]
        rw [ht, Nat.pow_add, Nat.pow_two, Nat.mul_comm 4 (p ^ r)]
        have h9 : 4 ≤ p * p := by have := Nat.mul_le_mul hp3 hp3; omega
        exact Nat.mul_le_mul_left (p ^ r) h9
      · have hp2 : p = 2 := by have := hp.1; omega
        have ht : t + 1 = r + 3 := by dsimp only [t]; simp [hp3]
        rw [ht, Nat.pow_add, Nat.mul_comm 4 (p ^ r), hp2]
        exact Nat.mul_le_mul_left (2 ^ r) (by decide : 4 ≤ 2 ^ 3)
    have h1 : B.length * (4 * p ^ r) < 2 * p ^ r * U'.length :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left B.length h4) (Nat.lt_of_le_of_lt hB_pow htail)
    have h2 : (2 * B.length) * (2 * p ^ r) < U'.length * (2 * p ^ r) := by
      have ha : (2 * B.length) * (2 * p ^ r) = B.length * (4 * p ^ r) := by
        calc (2 * B.length) * (2 * p ^ r)
            = (B.length * 2) * (2 * p ^ r) := by rw [Nat.mul_comm 2 B.length]
          _ = B.length * (2 * (2 * p ^ r)) := Nat.mul_assoc ..
          _ = B.length * ((2 * 2) * p ^ r) := by rw [← Nat.mul_assoc 2 2 (p ^ r)]
          _ = B.length * (4 * p ^ r) := rfl
      rw [ha, Nat.mul_comm U'.length]; exact h1
    exact Nat.lt_of_mul_lt_mul_right h2
  -- Show |G| + |B| = |U'|, hence 2 * |G| > |U'|!
  have hGB : G.length + B.length = U'.length := by
    have haux : ∀ {α : Type} (L : List α) (P : α → Bool),
        (L.filter P).length + (L.filter (fun z => !P z)).length = L.length := by
      intro α L P
      induction L with
      | nil => simp
      | cons a as ih =>
        simp only [List.filter_cons]
        cases P a <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    exact haux U' isGood
  have h2G_gt : U'.length < 2 * G.length := by omega
  -- Closure of U' = ker(sliceV T v0) under subtraction!
  have hU'_sub : ∀ u ∈ U', vsub x u ∈ U' := by
    intro u hu
    refine List.mem_filter.mpr ⟨mem_allVecs p n1 _, ?_⟩
    rw [inZeroSet_iff_ker_sliceV, inKerBool_iff] at hx ⊢
    have hu' : inKerBool hp0 (matT (sliceV hp0 T v0)) u = true := by
      rw [← inZeroSet_iff_ker_sliceV]; exact (List.mem_filter.mp hu).2
    rw [inKerBool_iff] at hu'
    intro k
    have hlin : matMulVec hp0 (matT (sliceV hp0 T v0)) (vsub x u) k =
        fpSub (matMulVec hp0 (matT (sliceV hp0 T v0)) x k)
              (matMulVec hp0 (matT (sliceV hp0 T v0)) u k) := by
      unfold matMulVec vdot vsub
      rw [← fpSum_sub]
      exact fpSum_congr hp0 (fun i => fpMul_sub hp0 _ _ _)
    rw [hlin, hx k, hu' k, fpSub_self hp0]
  -- Pigeonhole: G and x - G are both Nodup subsets of U' with |G| + |x - G| = 2|G| > |U'|!
  let xG := G.map (fun u => vsub x u)
  have hxG_sub : ∀ w ∈ xG, w ∈ U' := by
    intro w hw; rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
    exact hU'_sub u (List.mem_filter.mp hu).1
  have hG_nd : G.Nodup := list_nodup_filter _ (list_nodup_filter _ (nodup_allVecs p n1))
  have hxG_nd : xG.Nodup := by
    refine list_nodup_map (fun u1 u2 heq => ?_) hG_nd
    funext i
    have hi := congrFun heq i; unfold vsub fpSub at hi
    have hi2 := congrArg (fun z => fpSub z (x i)) hi
    rw [fpAdd_comm (x i) (fpNeg (u1 i)), fpAdd_sub_cancel hp0,
        fpAdd_comm (x i) (fpNeg (u2 i)), fpAdd_sub_cancel hp0] at hi2
    have hi3 := congrArg fpNeg hi2
    rw [fpNeg_neg hp0, fpNeg_neg hp0] at hi3; exact hi3
  have hinter : ∃ u1 ∈ G, u1 ∈ xG := Classical.byContradiction fun hdisj => by
    have hnd_app : (G ++ xG).Nodup := by
      rw [List.nodup_append]
      exact ⟨hG_nd, hxG_nd, fun a ha b hb heq => hdisj ⟨a, ha, heq ▸ hb⟩⟩
    have hsub_app : ∀ w ∈ G ++ xG, w ∈ U' := fun w hw => by
      rcases List.mem_append.mp hw with h1 | h2
      · exact (List.mem_filter.mp h1).1
      · exact hxG_sub w h2
    have hbound := list_nodup_len_le hnd_app hsub_app
    rw [List.length_append, List.length_map] at hbound
    omega
  rcases hinter with ⟨u1, hu1, hu1_xG⟩
  rcases List.mem_map.mp hu1_xG with ⟨u2, hu2, hx_eq⟩
  -- x = u1 + u2 with BOTH u1, u2 ∈ G!
  have hx_sum : x = vadd u1 u2 := by
    funext i
    have hi := congrFun hx_eq i
    unfold vadd
    rw [← hi]; exact (fpSub_add_cancel hp0 (x i) (u2 i)).symm
  have hr1 : matRank hp (sliceU hp0 T u1) ≤ t := by
    have h := (List.mem_filter.mp hu1).2; unfold isGood at h; exact of_decide_eq_true h
  have hr2 : matRank hp (sliceU hp0 T u2) ≤ t := by
    have h := (List.mem_filter.mp hu2).2; unfold isGood at h; exact of_decide_eq_true h
  rw [hx_sum, sliceU_add]
  exact Nat.le_trans (matRank_add_le hp _ _) (by omega)

/-! ### Part 6: Schur-Complement Halving (`∀ p ≥ 2`!) & Atkinson–Lloyd Zero-Block (`p > ρ`) -/

/-- Block-diagonal matrix `diag(X, I_s)` has rank `≥ matRank X + s`. -/
theorem matRank_block_diag_id {p ρ s : Nat} (hp : IsPrime p) (X : Mat p ρ ρ) :
    let hp0 : 0 < p := by have := hp.1; omega
    let D : Mat p (ρ + s) (ρ + s) := fun i j =>
      if hi : i.val < ρ then
        if hj : j.val < ρ then X ⟨i.val, hi⟩ ⟨j.val, hj⟩ else fpZero hp0
      else
        if _hj : j.val < ρ then fpZero hp0
        else if i = j then fpOne hp.1 else fpZero hp0
    matRank hp X + s ≤ matRank hp D := by
  have hp0 : 0 < p := by have := hp.1; omega
  intro hp0' D
  -- Combine biorthogonal witness (VX, ZX) of X (size rX = matRank hp X) with basis vectors e_{ρ+q} (size s)!
  rcases matRank_hasBiorthogonal hp X with ⟨VX, ZX, hVZX⟩
  let rX := matRank hp X
  let V : Fin (rX + s) → Vec p (ρ + s) := fun k i =>
    if hk : k.val < rX then
      if hi : i.val < ρ then VX ⟨k.val, hk⟩ ⟨i.val, hi⟩ else fpZero hp0
    else
      if i.val = ρ + (k.val - rX) then fpOne hp.1 else fpZero hp0
  let Z : Fin (rX + s) → Vec p (ρ + s) := fun k j =>
    if hk : k.val < rX then
      if hj : j.val < ρ then ZX ⟨k.val, hk⟩ ⟨j.val, hj⟩ else fpZero hp0
    else
      if j.val = ρ + (k.val - rX) then fpOne hp.1 else fpZero hp0
  have hbio : HasBiorthogonal hp.1 D (rX + s) := by
    refine ⟨V, Z, fun a b => ?_⟩
    rw [bilin_eq_double_sum, fpSum_fin_add hp0]
    by_cases ha : a.val < rX
    · -- Top part of V a is VX a, bottom part is 0!
      have hbot : fpSum hp0 (fun i : Fin s => fpSum hp0 (fun j =>
          fpMul (V a ⟨ρ + i.val, by omega⟩) (fpMul (D ⟨ρ + i.val, by omega⟩ j) (Z b j)))) = fpZero hp0 := by
        rw [fpSum_congr hp0 (g := fun _ => fpZero hp0) (fun i => by
          rw [fpSum_congr hp0 (g := fun _ => fpZero hp0) (fun j => by
            have hnot : ¬ (ρ + i.val < ρ) := by omega
            simp [V, ha, hnot, fpZero_mul hp0]), fpSum_zero]), fpSum_zero]
      rw [hbot, fpAdd_zero]
      by_cases hb : b.val < rX
      · have heq_sum : fpSum hp0 (fun i : Fin ρ => fpSum hp0 (fun j : Fin (ρ + s) =>
            fpMul (V a ⟨i.val, by omega⟩) (fpMul (D ⟨i.val, by omega⟩ j) (Z b j)))) =
            bilin hp0 X (VX ⟨a.val, ha⟩) (ZX ⟨b.val, hb⟩) := by
          rw [bilin_eq_double_sum]
          refine fpSum_congr hp0 (fun i => ?_)
          rw [fpSum_fin_add hp0]
          have hright0 : fpSum hp0 (fun j : Fin s =>
              fpMul (V a ⟨i.val, by omega⟩) (fpMul (D ⟨i.val, by omega⟩ ⟨ρ + j.val, by omega⟩) (Z b ⟨ρ + j.val, by omega⟩))) =
              fpZero hp0 := by
            rw [fpSum_congr hp0 (g := fun _ => fpZero hp0) (fun j => by
              have hnot : ¬ (ρ + j.val < ρ) := by omega
              simp [Z, hb, hnot, fpMul_zero hp0]), fpSum_zero]
          rw [hright0, fpAdd_zero]
          exact fpSum_congr hp0 (fun j => by simp [V, Z, D, ha, hb, i.isLt, j.isLt])
        rw [heq_sum, hVZX ⟨a.val, ha⟩ ⟨b.val, hb⟩]
        by_cases hab : a = b
        · subst hab; simp
        · have hne : (⟨a.val, ha⟩ : Fin rX) ≠ ⟨b.val, hb⟩ :=
            fun h => hab (Fin.ext (by have := congrArg Fin.val h; exact this))
          simp [hab, hne]
      · have hne : a ≠ b := fun h => hb (h ▸ ha)
        simp only [hne, ↓reduceIte]
        rw [fpSum_congr hp0 (g := fun _ => fpZero hp0) (fun i => by
          rw [fpSum_fin_add hp0]
          have h1 : fpSum hp0 (fun j : Fin ρ =>
              fpMul (V a ⟨i.val, by omega⟩) (fpMul (D ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) (Z b ⟨j.val, by omega⟩))) =
              fpZero hp0 := by
            rw [fpSum_congr hp0 (g := fun _ => fpZero hp0) (fun j => by
              have hneq : j.val ≠ ρ + (b.val - rX) := by omega
              simp [Z, hb, hneq, fpMul_zero hp0]), fpSum_zero]
          have h2 : fpSum hp0 (fun j : Fin s =>
              fpMul (V a ⟨i.val, by omega⟩) (fpMul (D ⟨i.val, by omega⟩ ⟨ρ + j.val, by omega⟩) (Z b ⟨ρ + j.val, by omega⟩))) =
              fpZero hp0 := by
            rw [fpSum_congr hp0 (g := fun _ => fpZero hp0) (fun j => by
              have hnot : ¬ (ρ + j.val < ρ) := by omega
              simp [D, i.isLt, hnot, fpZero_mul hp0, fpMul_zero hp0]), fpSum_zero]
          rw [h1, h2, fpAdd_zero]), fpSum_zero]
    · -- Bottom part of V a is e_{ρ + (a - rX)}, top part is 0!
      have htop : fpSum hp0 (fun i : Fin ρ => fpSum hp0 (fun j =>
          fpMul (V a ⟨i.val, by omega⟩) (fpMul (D ⟨i.val, by omega⟩ j) (Z b j)))) = fpZero hp0 := by
        rw [fpSum_congr hp0 (g := fun _ => fpZero hp0) (fun i => by
          rw [fpSum_congr hp0 (g := fun _ => fpZero hp0) (fun j => by
            have hneq : i.val ≠ ρ + (a.val - rX) := by omega
            simp [V, ha, hneq, fpZero_mul hp0]), fpSum_zero]), fpSum_zero]
      rw [htop, fpZero_add]
      let a' : Fin s := ⟨a.val - rX, by have := a.isLt; omega⟩
      rw [fpSum_single hp0 a' _ (fun i hi => by
        rw [fpSum_congr hp0 (g := fun _ => fpZero hp0) (fun j => by
          have hneq : i.val ≠ a.val - rX := fun h => hi (Fin.ext (by dsimp only [a']; exact h))
          simp [V, ha, hneq, fpZero_mul hp0]), fpSum_zero])]
      rw [fpSum_fin_add hp0]
      have hleft0 : fpSum hp0 (fun j : Fin ρ =>
          fpMul (V a ⟨ρ + a'.val, by omega⟩) (fpMul (D ⟨ρ + a'.val, by omega⟩ ⟨j.val, by omega⟩) (Z b ⟨j.val, by omega⟩))) =
          fpZero hp0 := by
        rw [fpSum_congr hp0 (g := fun _ => fpZero hp0) (fun j => by
          have hnot : ¬ (ρ + a'.val < ρ) := by omega
          simp [D, hnot, j.isLt, fpZero_mul hp0, fpMul_zero hp0]), fpSum_zero]
      rw [hleft0, fpZero_add]
      rw [fpSum_single hp0 a' _ (fun j hj => by
        have hnot1 : ¬ (ρ + a'.val < ρ) := by omega
        have hnot2 : ¬ (ρ + j.val < ρ) := by omega
        have hne : (⟨ρ + a'.val, by omega⟩ : Fin (ρ + s)) ≠ ⟨ρ + j.val, by omega⟩ :=
          fun h => hj (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
        simp [D, hnot1, hnot2, hne, fpZero_mul hp0, fpMul_zero hp0])]
      have hnot1 : ¬ (ρ + a'.val < ρ) := by omega
      by_cases hb : b.val < rX
      · have hne : a ≠ b := fun h => ha (h ▸ hb)
        simp [V, Z, D, ha, hb, hnot1, hne, fpMul_zero hp0]
      · by_cases hab : a = b
        · subst hab; simp [V, Z, D, ha, a', hnot1, fpOne_mul hp.1]
        · have hneq2 : a.val - rX ≠ b.val - rX := fun h =>
            hab (Fin.ext (by omega))
          have hnot2 : ¬ (ρ + (a.val - rX) < ρ) := by omega
          simp [V, Z, D, ha, hb, a', hnot2, hneq2, hab, fpMul_zero hp0]
  exact biorthogonal_le_rank hp hbio (matRank_hasRankLe hp D)

/-- **SCHUR-COMPLEMENT HALVING THEOREM (`∀ p ≥ 2`, ZERO FIELD-SIZE RESTRICTION!):**
    Let `M₀` have rank `ρ` with biorthogonal witness `(V₀, Z₀)`, let `M` be ANY matrix,
    and suppose the restriction of `M` to `ker(M₀ᵀ) × ker(M₀)` has a biorthogonal witness
    `(A, B)` of size `s` (meaning `∀ p q, ⟨A p, M (B q)⟩ = δ_{p,q}` with `M₀ᵀ (A p) = 0` and
    `M₀ (B q) = 0`). Then:
      `ρ + 2 * s ≤ matRank hp M + matRank hp (matAdd M₀ M)`!
    In particular, if BOTH `matRank hp M ≤ ρ` AND `matRank hp (matAdd M₀ M) ≤ ρ`, then
    **`2 * s ≤ ρ`**, cutting the maximum rank of the complementary block strictly in half
    over **EVERY** prime field `𝔽_p` (including `𝔽_2`!)! -/
theorem schur_complement_halving {p m n ρ s : Nat} (hp : IsPrime p)
    (M0 M : Mat p m n)
    (V0 : Fin ρ → Vec p m) (Z0 : Fin ρ → Vec p n)
    (hV0Z0 : ∀ i j : Fin ρ, bilin (by have := hp.1; omega) M0 (V0 i) (Z0 j) =
      if i = j then fpOne hp.1 else fpZero (by have := hp.1; omega))
    (A : Fin s → Vec p m) (B : Fin s → Vec p n)
    (hA_ker : ∀ q : Fin s, ∀ w : Vec p n, bilin (by have := hp.1; omega) M0 (A q) w = fpZero (by have := hp.1; omega))
    (hB_ker : ∀ q : Fin s, ∀ v : Vec p m, bilin (by have := hp.1; omega) M0 v (B q) = fpZero (by have := hp.1; omega))
    (hAB : ∀ q1 q2 : Fin s, bilin (by have := hp.1; omega) M (A q1) (B q2) =
      if q1 = q2 then fpOne hp.1 else fpZero (by have := hp.1; omega)) :
    ρ + 2 * s ≤ matRank hp M + matRank hp (matAdd M0 M) := by
  have hp0 : 0 < p := by have := hp.1; omega
  -- Define Schur-eliminated test vectors:
  --   vTilde i = V0 i - ∑_{q < s} ⟨V0 i, M (B q)⟩ · A q
  --   zTilde j = Z0 j - ∑_{q < s} ⟨A q, M (Z0 j)⟩ · B q
  let vTilde : Fin ρ → Vec p m := fun i x =>
    fpSub (V0 i x) (fpSum hp0 (fun q : Fin s => fpMul (bilin hp0 M (V0 i) (B q)) (A q x)))
  let zTilde : Fin ρ → Vec p n := fun j y =>
    fpSub (Z0 j y) (fpSum hp0 (fun q : Fin s => fpMul (bilin hp0 M (A q) (Z0 j)) (B q y)))
  -- Linearity helpers for ∑_q c_q · A q and ∑_q c_q · B q
  have hbilin_sumA : ∀ (N : Mat p m n) (c : Fin s → Fin p) (w : Vec p n),
      bilin hp0 N (fun x => fpSum hp0 (fun q => fpMul (c q) (A q x))) w =
      fpSum hp0 (fun q => fpMul (c q) (bilin hp0 N (A q) w)) := by
    intro N c w
    rw [bilin_eq_double_sum]
    have h1 : ∀ x y, fpMul (fpSum hp0 (fun q => fpMul (c q) (A q x))) (fpMul (N x y) (w y)) =
        fpSum hp0 (fun q => fpMul (c q) (fpMul (A q x) (fpMul (N x y) (w y)))) := by
      intro x y; rw [← fpSum_mul_right]
      exact fpSum_congr hp0 (fun q => fpMul_assoc ..)
    rw [fpSum_congr hp0 (fun x => fpSum_congr hp0 (fun y => h1 x y)),
        fpSum_congr hp0 (fun x => fpSum_comm hp0 _), fpSum_comm hp0]
    refine fpSum_congr hp0 (fun q => ?_)
    rw [bilin_eq_double_sum, ← fpSum_mul_left]
    exact fpSum_congr hp0 (fun x => fpSum_mul_left hp0 (c q) _)
  have hbilin_sumB : ∀ (N : Mat p m n) (v : Vec p m) (c : Fin s → Fin p),
      bilin hp0 N v (fun y => fpSum hp0 (fun q => fpMul (c q) (B q y))) =
      fpSum hp0 (fun q => fpMul (c q) (bilin hp0 N v (B q))) := by
    intro N v c
    rw [bilin_eq_double_sum]
    have h1 : ∀ x y, fpMul (v x) (fpMul (N x y) (fpSum hp0 (fun q => fpMul (c q) (B q y)))) =
        fpSum hp0 (fun q => fpMul (c q) (fpMul (v x) (fpMul (N x y) (B q y)))) := by
      intro x y; rw [← fpSum_mul_left, ← fpSum_mul_left]
      exact fpSum_congr hp0 (fun q => by
        rw [← fpMul_assoc (N x y), fpMul_comm (N x y) (c q), fpMul_assoc (c q),
            ← fpMul_assoc (v x), fpMul_comm (v x) (c q), fpMul_assoc (c q)])
    rw [fpSum_congr hp0 (fun x => fpSum_congr hp0 (fun y => h1 x y)),
        fpSum_congr hp0 (fun x => fpSum_comm hp0 _), fpSum_comm hp0]
    refine fpSum_congr hp0 (fun q => ?_)
    rw [bilin_eq_double_sum, ← fpSum_mul_left]
    exact fpSum_congr hp0 (fun x => fpSum_mul_left hp0 (c q) _)
  -- Check off-diagonal zeros on M!
  have hM_vB : ∀ i q, bilin hp0 M (vTilde i) (B q) = fpZero hp0 := by
    intro i q
    dsimp only [vTilde]
    change bilin hp0 M (vsub (V0 i) (fun x => fpSum hp0 (fun q' => fpMul (bilin hp0 M (V0 i) (B q')) (A q' x)))) (B q) = _
    rw [bilin_sub_left, hbilin_sumA]
    rw [fpSum_single hp0 q _ (fun q' hq' => by rw [hAB q' q]; simp [hq', fpMul_zero hp0])]
    rw [hAB q q]; simp [fpMul_one hp.1, fpSub_self hp0]
  have hM_Az : ∀ q j, bilin hp0 M (A q) (zTilde j) = fpZero hp0 := by
    intro q j
    dsimp only [zTilde]
    change bilin hp0 M (A q) (vsub (Z0 j) (fun y => fpSum hp0 (fun q' => fpMul (bilin hp0 M (A q') (Z0 j)) (B q' y)))) = _
    rw [bilin_sub_right, hbilin_sumB]
    rw [fpSum_single hp0 q _ (fun q' hq' => by rw [hAB q q']; have : q ≠ q' := hq'.symm; simp [this, fpMul_zero hp0])]
    rw [hAB q q]; simp [fpMul_one hp.1, fpSub_self hp0]
  -- Check M0 on vTilde and zTilde!
  have hM0_vz : ∀ i j, bilin hp0 M0 (vTilde i) (zTilde j) = if i = j then fpOne hp.1 else fpZero hp0 := by
    intro i j
    dsimp only [vTilde, zTilde]
    change bilin hp0 M0
      (vsub (V0 i) (fun x => fpSum hp0 (fun q => fpMul (bilin hp0 M (V0 i) (B q)) (A q x))))
      (vsub (Z0 j) (fun y => fpSum hp0 (fun q => fpMul (bilin hp0 M (A q) (Z0 j)) (B q y)))) = _
    rw [bilin_sub_left, hbilin_sumA]
    have h0a : fpSum hp0 (fun q => fpMul (bilin hp0 M (V0 i) (B q))
        (bilin hp0 M0 (A q) (vsub (Z0 j) (fun y => fpSum hp0 (fun q' => fpMul (bilin hp0 M (A q') (Z0 j)) (B q' y)))))) = fpZero hp0 := by
      rw [fpSum_congr hp0 (g := fun _ => fpZero hp0) (fun q => by rw [hA_ker, fpMul_zero hp0]), fpSum_zero]
    rw [h0a, fpSub, fpNeg_zero hp0, fpAdd_zero, bilin_sub_right, hbilin_sumB]
    have h0b : fpSum hp0 (fun q => fpMul (bilin hp0 M (A q) (Z0 j)) (bilin hp0 M0 (V0 i) (B q))) = fpZero hp0 := by
      rw [fpSum_congr hp0 (g := fun _ => fpZero hp0) (fun q => by rw [hB_ker, fpMul_zero hp0]), fpSum_zero]
    rw [h0b, fpSub, fpNeg_zero hp0, fpAdd_zero]
    exact hV0Z0 i j
  -- Assemble the (ρ + s) test vectors U_all and W_all!
  let Uall : Fin (ρ + s) → Vec p m := fun k =>
    if hk : k.val < ρ then vTilde ⟨k.val, hk⟩ else A ⟨k.val - ρ, by omega⟩
  let Wall : Fin (ρ + s) → Vec p n := fun k =>
    if hk : k.val < ρ then zTilde ⟨k.val, hk⟩ else B ⟨k.val - ρ, by omega⟩
  let X : Mat p ρ ρ := fun i j => bilin hp0 M (vTilde i) (zTilde j)
  let Iρ : Mat p ρ ρ := fun i j => if i = j then fpOne hp.1 else fpZero hp0
  -- Pullback of M along (Uall, Wall) is EXACTLY diag(X, I_s)!
  have hpullM : (fun i j => bilin hp0 M (Uall i) (Wall j)) =
      (fun i j : Fin (ρ + s) =>
        if hi : i.val < ρ then
          if hj : j.val < ρ then X ⟨i.val, hi⟩ ⟨j.val, hj⟩ else fpZero hp0
        else
          if _hj : j.val < ρ then fpZero hp0
          else if i = j then fpOne hp.1 else fpZero hp0) := by
    funext i j
    by_cases hi : i.val < ρ <;> by_cases hj : j.val < ρ
    · simp [Uall, Wall, X, hi, hj]
    · simp [Uall, Wall, hi, hj, hM_vB]
    · simp [Uall, Wall, hi, hj, hM_Az]
    · simp only [Uall, Wall, hi, hj, ↓reduceDIte]
      rw [hAB]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.val - ρ, by omega⟩ : Fin s) ≠ ⟨j.val - ρ, by omega⟩ :=
          fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
        simp [hij, hne]
  -- Pullback of (M0 + M) along (Uall, Wall) is EXACTLY diag(I_ρ + X, I_s)!
  have hpullSum : (fun i j => bilin hp0 (matAdd M0 M) (Uall i) (Wall j)) =
      (fun i j : Fin (ρ + s) =>
        if hi : i.val < ρ then
          if hj : j.val < ρ then matAdd Iρ X ⟨i.val, hi⟩ ⟨j.val, hj⟩ else fpZero hp0
        else
          if _hj : j.val < ρ then fpZero hp0
          else if i = j then fpOne hp.1 else fpZero hp0) := by
    funext i j
    rw [bilin_matAdd]
    by_cases hi : i.val < ρ <;> by_cases hj : j.val < ρ
    · simp [Uall, Wall, matAdd, Iρ, X, hi, hj, hM0_vz]
    · simp [Uall, Wall, hi, hj, hB_ker, hM_vB, fpAdd_zero]
    · simp [Uall, Wall, hi, hj, hA_ker, hM_Az, fpAdd_zero]
    · simp only [Uall, Wall, hi, hj, ↓reduceDIte, hA_ker, fpZero_add]
      rw [hAB]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.val - ρ, by omega⟩ : Fin s) ≠ ⟨j.val - ρ, by omega⟩ :=
          fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
        simp [hij, hne]
  have h1 : matRank hp X + s ≤ matRank hp M := by
    have hpb := matRank_bilin_pullback_le hp M Uall Wall
    rw [hpullM] at hpb
    exact Nat.le_trans (matRank_block_diag_id hp X) hpb
  have h2 : matRank hp (matAdd Iρ X) + s ≤ matRank hp (matAdd M0 M) := by
    have hpb := matRank_bilin_pullback_le hp (matAdd M0 M) Uall Wall
    rw [hpullSum] at hpb
    exact Nat.le_trans (matRank_block_diag_id hp (matAdd Iρ X)) hpb
  -- Subadditivity: matRank(I_ρ) ≤ matRank(I_ρ + X) + matRank(-X) = matRank(I_ρ + X) + matRank(X)!
  have hI_le : ρ ≤ matRank hp (matAdd Iρ X) + matRank hp X := by
    have hIeq : Iρ = matAdd (matAdd Iρ X) (fun i j => fpNeg (X i j)) := by
      funext i j; unfold matAdd; exact (fpAdd_sub_cancel hp0 (Iρ i j) (X i j)).symm
    have hIr : ρ ≤ matRank hp Iρ :=
      identity_mat_rank_ge hp ρ (matRank hp Iρ) (matRank_hasRankLe hp Iρ)
    rw [hIeq] at hIr
    have hsub := matRank_add_le hp (matAdd Iρ X) (fun i j => fpNeg (X i j))
    rw [matRank_neg_eq hp X] at hsub
    exact Nat.le_trans hIr hsub
  omega

/-! ### Part 7: Bounded-Rank Subspace Slice-Rank Theorem (ALL Primes `p ≥ 2` via Halving!) -/

/-- A trilinear form restricted to `U'` (given as a subspace of `𝔽_p^{n₁}`) has a
    slice-rank `≤ s` decomposition on `U' × V × W`. -/
def HasSliceRankLeOn {p n1 n2 n3 : Nat} (hp : 0 < p) (T : Tensor3 p n1 n2 n3)
    (P : Vec p n1 → Prop) (s : Nat) : Prop :=
  ∃ (a b : Nat), a + b ≤ s ∧
    ∃ (β : Fin a → Vec p n2) (C : Fin a → Mat p n1 n3)
      (γ : Fin b → Vec p n3) (D : Fin b → Mat p n1 n2),
      ∀ u, P u → ∀ v w,
        evalT3 hp T u v w =
          fpAdd (fpSum hp (fun idx : Fin a => fpMul (vdot hp (β idx) v) (bilin hp (C idx) u w)))
                (fpSum hp (fun idx : Fin b => fpMul (vdot hp (γ idx) w) (bilin hp (D idx) u v)))

/-- Helper: decomposing `T` by projecting `v` and `w` against a rank-`ρ` matrix `M₀ = T[u₀]`
    peels off `2ρ` slices and leaves the projected tensor `T_rem` whose slices vanish on
    `V₁ × W` and `V × W₁`, and coincide with `T[u]` restricted to `ker(M₀ᵀ) × ker(M₀)`! -/
theorem slice_rank_bounded_subspace_halving {p n1 n2 n3 : Nat} (hp : IsPrime p) :
    ∀ (ρ : Nat) (T : Tensor3 p n1 n2 n3) (P : Vec p n1 → Prop),
      (∀ u1 u2, P u1 → P u2 → P (vadd u1 u2)) →
      (∀ u, P u → matRank hp (sliceU (by have := hp.1; omega) T u) ≤ ρ) →
      HasSliceRankLeOn (by have := hp.1; omega) T P (4 * ρ) := by
  have hp0 : 0 < p := by have := hp.1; omega
  intro ρ
  induction ρ using Nat.strongRecOn with
  | ind ρ ih =>
    intro T P hPadd hbound
    by_cases hallz : ∀ u, P u → matRank hp (sliceU hp0 T u) = 0
    · refine ⟨0, 0, Nat.zero_le _, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun u hu v w => ?_⟩
      rw [evalT3_eq_bilin_sliceU]
      have hz := (matRank_eq_zero_iff hp (sliceU hp0 T u)).mp (hallz u hu)
      rw [bilin_eq_double_sum]
      rw [fpSum_congr hp0 (g := fun _ => fpZero hp0) (fun i => by
        rw [fpSum_congr hp0 (g := fun _ => fpZero hp0) (fun j => by
          rw [hz i j, fpZero_mul hp0, fpMul_zero hp0]), fpSum_zero]), fpSum_zero]
      simp [fpSum, fpAdd_zero]
    · -- Pick `u0` achieving the maximum rank `ρ0` (`1 ≤ ρ0 ≤ ρ`) over `{u : P u}`!
      have hex_max : ∃ u0, P u0 ∧ 1 ≤ matRank hp (sliceU hp0 T u0) ∧
          ∀ u, P u → matRank hp (sliceU hp0 T u) ≤ matRank hp (sliceU hp0 T u0) := by
        -- Find max over finite bound `ρ`:
        have hfind : ∀ k : Nat, (∃ u, P u ∧ 1 ≤ matRank hp (sliceU hp0 T u)) →
            (∀ u, P u → matRank hp (sliceU hp0 T u) ≤ k) →
            ∃ u0, P u0 ∧ 1 ≤ matRank hp (sliceU hp0 T u0) ∧
              ∀ u, P u → matRank hp (sliceU hp0 T u) ≤ matRank hp (sliceU hp0 T u0) := by
          intro k
          induction k with
          | zero =>
            intro ⟨u, hu, h1⟩ hle; have := hle u hu; omega
          | succ k ihk =>
            intro hex1 hle
            by_cases hhit : ∃ u, P u ∧ matRank hp (sliceU hp0 T u) = k + 1
            · rcases hhit with ⟨u0, hu0, hr0⟩
              exact ⟨u0, hu0, by omega, fun u hu => by rw [hr0]; exact hle u hu⟩
            · exact ihk hex1 (fun u hu => by
                have h1 := hle u hu
                have hne : matRank hp (sliceU hp0 T u) ≠ k + 1 := fun h => hhit ⟨u, hu, h⟩
                omega)
        have hex1 : ∃ u, P u ∧ 1 ≤ matRank hp (sliceU hp0 T u) :=
          Classical.byContradiction fun hno =>
            hallz fun u hu => Classical.byContradiction fun hne => hno ⟨u, hu, by omega⟩
        exact hfind ρ hex1 hbound
      rcases hex_max with ⟨u0, hu0, hρ0_pos, hρ0_max⟩
      let M0 := sliceU hp0 T u0
      let ρ0 := matRank hp M0
      have hρ0_le : ρ0 ≤ ρ := hbound u0 hu0
      -- Extract exact Schur-peeled decomposition of M0!
      obtain ⟨r0, V0, Z0, hbio0, hdec0⟩ := schur_peel_by_rows hp n2 M0 (by
        unfold nonzeroRowCount; exact Nat.le_trans (List.length_filter_le _ _) (by simp))
      have hr0_eq : r0 = ρ0 := (matRank_eq_of_both hp
        ⟨fun k => matMulVec hp0 M0 (Z0 k), fun k => matMulVec hp0 (matT M0) (V0 k), hdec0⟩
        ⟨V0, Z0, hbio0⟩).symm
      subst hr0_eq
      -- Define projections onto ker(M0ᵀ) and ker(M0):
      --   projV v := v - ∑_{k < ρ0} ⟨v, M0 (Z0 k)⟩ · V0 k
      --   projW w := w - ∑_{k < ρ0} ⟨V0 k, M0 w⟩ · Z0 k
      let colM0 : Fin ρ0 → Vec p n2 := fun k => matMulVec hp0 M0 (Z0 k)
      let rowM0 : Fin ρ0 → Vec p n3 := fun k => matMulVec hp0 (matT M0) (V0 k)
      let projV : Vec p n2 → Vec p n2 := fun v x =>
        fpSub (v x) (fpSum hp0 (fun k : Fin ρ0 => fpMul (vdot hp0 v (colM0 k)) (V0 k x)))
      let projW : Vec p n3 → Vec p n3 := fun w y =>
        fpSub (w y) (fpSum hp0 (fun k : Fin ρ0 => fpMul (vdot hp0 (rowM0 k) w) (Z0 k y)))
      -- Verify projV v ∈ ker(M0ᵀ) and projW w ∈ ker(M0)!
      have hrow_bilin : ∀ k w, vdot hp0 (rowM0 k) w = bilin hp0 M0 (V0 k) w := by
        intro k w; unfold rowM0 bilin vdot matMulVec matT
        dsimp only [vdot]
        have h1 : ∀ j, fpMul (fpSum hp0 (fun i => fpMul (M0 i j) (V0 k i))) (w j) =
            fpSum hp0 (fun i => fpMul (V0 k i) (fpMul (M0 i j) (w j))) := by
          intro j; rw [← fpSum_mul_right]
          exact fpSum_congr hp0 (fun i => by rw [fpMul_comm (M0 i j) (V0 k i), fpMul_assoc])
        rw [fpSum_congr hp0 h1, fpSum_comm hp0]
        exact fpSum_congr hp0 (fun i => fpSum_mul_left hp0 (V0 k i) _)
      have hM0_bilin : ∀ a b, bilin hp0 M0 a b =
          fpSum hp0 (fun k => fpMul (vdot hp0 a (colM0 k)) (vdot hp0 (rowM0 k) b)) := by
        intro a b
        rw [bilin_eq_double_sum]
        have h1 : ∀ i j, fpMul (a i) (fpMul (M0 i j) (b j)) =
            fpSum hp0 (fun k => fpMul (fpMul (a i) (colM0 k i)) (fpMul (rowM0 k j) (b j))) := by
          intro i j; rw [hdec0 i j, ← fpSum_mul_right, ← fpSum_mul_left]
          exact fpSum_congr hp0 (fun k => by rw [fpMul_assoc, fpMul_assoc, ← fpMul_assoc (colM0 k i)])
        rw [fpSum_congr hp0 (fun i => fpSum_congr hp0 (fun j => h1 i j)),
            fpSum_congr hp0 (fun i => fpSum_comm hp0 _), fpSum_comm hp0]
        refine fpSum_congr hp0 (fun k => ?_)
        unfold vdot; rw [← fpSum_mul_right]
        exact fpSum_congr hp0 (fun i => fpSum_mul_left hp0 _ _)
      have hprojV_ker : ∀ v w, bilin hp0 M0 (projV v) w = fpZero hp0 := by
        intro v w
        rw [hM0_bilin]
        rw [fpSum_congr hp0 (g := fun _ => fpZero hp0) (fun k => ?_), fpSum_zero]
        have hdot0 : vdot hp0 (projV v) (colM0 k) = fpZero hp0 := by
          have h2 : fpSum hp0 (fun x => fpMul (fpSum hp0 (fun k' => fpMul (vdot hp0 v (colM0 k')) (V0 k' x))) (colM0 k x)) =
              fpSum hp0 (fun k' => fpMul (vdot hp0 v (colM0 k')) (bilin hp0 M0 (V0 k') (Z0 k))) := by
            have h3 : ∀ x, fpMul (fpSum hp0 (fun k' => fpMul (vdot hp0 v (colM0 k')) (V0 k' x))) (colM0 k x) =
                fpSum hp0 (fun k' => fpMul (vdot hp0 v (colM0 k')) (fpMul (V0 k' x) (colM0 k x))) := by
              intro x; rw [← fpSum_mul_right]; exact fpSum_congr hp0 (fun k' => fpMul_assoc ..)
            rw [fpSum_congr hp0 h3, fpSum_comm hp0]
            exact fpSum_congr hp0 (fun k' => fpSum_mul_left hp0 _ _)
          show fpSum hp0 (fun x => fpMul (projV v x) (colM0 k x)) = fpZero hp0
          dsimp only [projV]
          rw [fpSum_congr hp0 (fun x => fpSub_mul hp0 _ _ _), fpSum_sub hp0, h2,
              fpSum_single hp0 k _ (fun k' hk' => by rw [hbio0 k' k]; simp [hk', fpMul_zero hp0]),
              hbio0 k k]
          simp only [↓reduceIte, fpMul_one hp.1]
          exact fpSub_self hp0 _
        rw [hdot0, fpZero_mul hp0]
      have hprojW_ker : ∀ v w, bilin hp0 M0 v (projW w) = fpZero hp0 := by
        intro v w
        rw [hM0_bilin]
        rw [fpSum_congr hp0 (g := fun _ => fpZero hp0) (fun k => ?_), fpSum_zero]
        have hdot0 : vdot hp0 (rowM0 k) (projW w) = fpZero hp0 := by
          have h2 : fpSum hp0 (fun y => fpMul (rowM0 k y) (fpSum hp0 (fun k' => fpMul (vdot hp0 (rowM0 k') w) (Z0 k' y)))) =
              fpSum hp0 (fun k' => fpMul (vdot hp0 (rowM0 k') w) (bilin hp0 M0 (V0 k) (Z0 k'))) := by
            have h3 : ∀ y, fpMul (rowM0 k y) (fpSum hp0 (fun k' => fpMul (vdot hp0 (rowM0 k') w) (Z0 k' y))) =
                fpSum hp0 (fun k' => fpMul (vdot hp0 (rowM0 k') w) (fpMul (rowM0 k y) (Z0 k' y))) := by
              intro y; rw [← fpSum_mul_left]
              exact fpSum_congr hp0 (fun k' => by rw [← fpMul_assoc, fpMul_comm (rowM0 k y), fpMul_assoc])
            rw [fpSum_congr hp0 h3, fpSum_comm hp0]
            refine fpSum_congr hp0 (fun k' => ?_)
            rw [← hrow_bilin k (Z0 k')]
            exact fpSum_mul_left hp0 _ _
          show fpSum hp0 (fun y => fpMul (rowM0 k y) (projW w y)) = fpZero hp0
          dsimp only [projW]
          rw [fpSum_congr hp0 (fun y => fpMul_sub hp0 _ _ _), fpSum_sub hp0, h2,
              fpSum_single hp0 k _ (fun k' hk' => by rw [hbio0 k k']; have : k ≠ k' := hk'.symm; simp [this, fpMul_zero hp0]),
              hbio0 k k]
          simp only [↓reduceIte, fpMul_one hp.1]
          exact fpSub_self hp0 _
        rw [hdot0, fpMul_zero hp0]
      -- Define the projected remainder 3-tensor `T_rem i j k := evalT3 T (e_i) (projV e_j) (projW e_k)`!
      let Trem : Tensor3 p n1 n2 n3 := fun i j k =>
        bilin hp0 (sliceU hp0 T (vbasis hp.1 i)) (projV (vbasis hp.1 j)) (projW (vbasis hp.1 k))
      -- Show `sliceU Trem u` coincides with `bilin (sliceU T u) (projV e_j) (projW e_k)`!
      have hTrem_eval : ∀ u v w, evalT3 hp0 Trem u v w = bilin hp0 (sliceU hp0 T u) (projV v) (projW w) := by
        intro u v w
        -- First show projV is linear in v and projW is linear in w, and sliceU T is linear in u!
        have hsu_lin : ∀ j k, sliceU hp0 T u j k =
            fpSum hp0 (fun i => fpMul (u i) (sliceU hp0 T (vbasis hp.1 i) j k)) := by
          intro j k; unfold sliceU
          refine fpSum_congr hp0 (fun i => ?_)
          rw [fpSum_single hp0 i _ (fun i' hi' => by simp [vbasis, hi', fpMul_zero hp0])]
          simp [vbasis, fpMul_one hp.1, fpMul_comm]
        have hprojV_lin : ∀ x, projV v x = fpSum hp0 (fun j => fpMul (v j) (projV (vbasis hp.1 j) x)) := by
          intro x; unfold projV
          have h1 : v x = fpSum hp0 (fun j => fpMul (v j) (vbasis hp.1 j x)) := by
            rw [fpSum_single hp0 x _ (fun j hj => by
              have hne : x ≠ j := hj.symm; simp [vbasis, hne, fpMul_zero hp0])]
            simp [vbasis, fpMul_one hp.1]
          rw [h1]
          have h2 : fpSum hp0 (fun k => fpMul (vdot hp0 v (colM0 k)) (V0 k x)) =
              fpSum hp0 (fun j => fpMul (v j) (fpSum hp0 (fun k => fpMul (vdot hp0 (vbasis hp.1 j) (colM0 k)) (V0 k x)))) := by
            have h3 : ∀ k, fpMul (vdot hp0 v (colM0 k)) (V0 k x) =
                fpSum hp0 (fun j => fpMul (v j) (fpMul (colM0 k j) (V0 k x))) := by
              intro k; unfold vdot; rw [← fpSum_mul_right]; exact fpSum_congr hp0 (fun j => fpMul_assoc ..)
            rw [fpSum_congr hp0 h3, fpSum_comm hp0]
            refine fpSum_congr hp0 (fun j => ?_)
            rw [← fpSum_mul_left]
            exact fpSum_congr hp0 (fun k => by rw [vdot_basis_left hp.1])
          rw [h2, ← fpSum_sub]
          exact fpSum_congr hp0 (fun j => (fpMul_sub hp0 _ _ _).symm)
        have hprojW_lin : ∀ y, projW w y = fpSum hp0 (fun k => fpMul (w k) (projW (vbasis hp.1 k) y)) := by
          intro y; unfold projW
          have h1 : w y = fpSum hp0 (fun k => fpMul (w k) (vbasis hp.1 k y)) := by
            rw [fpSum_single hp0 y _ (fun k hk => by
              have hne : y ≠ k := hk.symm; simp [vbasis, hne, fpMul_zero hp0])]
            simp [vbasis, fpMul_one hp.1]
          rw [h1]
          have h2 : fpSum hp0 (fun r => fpMul (vdot hp0 (rowM0 r) w) (Z0 r y)) =
              fpSum hp0 (fun k => fpMul (w k) (fpSum hp0 (fun r => fpMul (vdot hp0 (rowM0 r) (vbasis hp.1 k)) (Z0 r y)))) := by
            have h3 : ∀ r, fpMul (vdot hp0 (rowM0 r) w) (Z0 r y) =
                fpSum hp0 (fun k => fpMul (w k) (fpMul (rowM0 r k) (Z0 r y))) := by
              intro r; unfold vdot; rw [← fpSum_mul_right]
              exact fpSum_congr hp0 (fun k => by rw [fpMul_comm (rowM0 r k) (w k), fpMul_assoc])
            rw [fpSum_congr hp0 h3, fpSum_comm hp0]
            refine fpSum_congr hp0 (fun k => ?_)
            rw [← fpSum_mul_left]
            exact fpSum_congr hp0 (fun r => by rw [vdot_basis_right hp.1])
          rw [h2, ← fpSum_sub]
          exact fpSum_congr hp0 (fun k => (fpMul_sub hp0 _ _ _).symm)
        -- Expand RHS bilinear form by trilinearity!
        rw [bilin_eq_double_sum]
        have hrhs : fpSum hp0 (fun x => fpSum hp0 (fun y =>
            fpMul (projV v x) (fpMul (sliceU hp0 T u x y) (projW w y)))) =
            fpSum hp0 (fun i => fpSum hp0 (fun j => fpSum hp0 (fun k =>
              fpMul (Trem i j k) (fpMul (u i) (fpMul (v j) (w k)))))) := by
          -- Stepwise sum interchange using hprojV_lin, hsu_lin, hprojW_lin
          have hstep : ∀ x y,
              fpMul (projV v x) (fpMul (sliceU hp0 T u x y) (projW w y)) =
              fpSum hp0 (fun i => fpSum hp0 (fun j => fpSum hp0 (fun k =>
                fpMul (fpMul (projV (vbasis hp.1 j) x) (fpMul (sliceU hp0 T (vbasis hp.1 i) x y) (projW (vbasis hp.1 k) y)))
                      (fpMul (u i) (fpMul (v j) (w k)))))) := by
            intro x y
            rw [hprojV_lin x, hsu_lin x y, hprojW_lin y]
            rw [← fpSum_mul_right]
            have ha : ∀ j, fpMul (fpMul (v j) (projV (vbasis hp.1 j) x))
                (fpMul (fpSum hp0 (fun i => fpMul (u i) (sliceU hp0 T (vbasis hp.1 i) x y)))
                       (fpSum hp0 (fun k => fpMul (w k) (projW (vbasis hp.1 k) y)))) =
                fpSum hp0 (fun i => fpSum hp0 (fun k =>
                  fpMul (fpMul (projV (vbasis hp.1 j) x) (fpMul (sliceU hp0 T (vbasis hp.1 i) x y) (projW (vbasis hp.1 k) y)))
                        (fpMul (u i) (fpMul (v j) (w k))))) := by
              intro j
              rw [← fpSum_mul_right, ← fpSum_mul_left]
              refine fpSum_congr hp0 (fun i => ?_)
              rw [← fpSum_mul_left, ← fpSum_mul_left]
              exact fpSum_congr hp0 (fun k => by
                -- Pure commutativity + associativity of 6 field elements!
                have h6 : ∀ a1 a2 a3 a4 a5 a6 : Fin p,
                    fpMul (fpMul a1 a2) (fpMul (fpMul a3 a4) (fpMul a5 a6)) =
                    fpMul (fpMul a2 (fpMul a4 a6)) (fpMul a3 (fpMul a1 a5)) := by
                  intro a1 a2 a3 a4 a5 a6
                  calc fpMul (fpMul a1 a2) (fpMul (fpMul a3 a4) (fpMul a5 a6))
                      = fpMul a1 (fpMul a2 (fpMul a3 (fpMul a4 (fpMul a5 a6)))) := by simp only [fpMul_assoc]
                    _ = fpMul a2 (fpMul a1 (fpMul a3 (fpMul a4 (fpMul a5 a6)))) := by
                        rw [← fpMul_assoc a1 a2, fpMul_comm a1 a2, fpMul_assoc]
                    _ = fpMul a2 (fpMul a4 (fpMul a6 (fpMul a3 (fpMul a1 a5)))) := by
                        congr 1
                        calc fpMul a1 (fpMul a3 (fpMul a4 (fpMul a5 a6)))
                            = fpMul a1 (fpMul a4 (fpMul a3 (fpMul a5 a6))) := by
                                congr 1; rw [← fpMul_assoc a3 a4, fpMul_comm a3 a4, fpMul_assoc]
                          _ = fpMul a4 (fpMul a1 (fpMul a3 (fpMul a5 a6))) := by
                                rw [← fpMul_assoc a1 a4, fpMul_comm a1 a4, fpMul_assoc]
                          _ = fpMul a4 (fpMul a1 (fpMul a3 (fpMul a6 a5))) := by
                                rw [fpMul_comm a5 a6]
                          _ = fpMul a4 (fpMul a1 (fpMul a6 (fpMul a3 a5))) := by
                                congr 2; rw [← fpMul_assoc a3 a6, fpMul_comm a3 a6, fpMul_assoc]
                          _ = fpMul a4 (fpMul a6 (fpMul a1 (fpMul a3 a5))) := by
                                congr 1; rw [← fpMul_assoc a1 a6, fpMul_comm a1 a6, fpMul_assoc]
                          _ = fpMul a4 (fpMul a6 (fpMul a3 (fpMul a1 a5))) := by
                                congr 2; rw [← fpMul_assoc a1 a3, fpMul_comm a1 a3, fpMul_assoc]
                    _ = fpMul (fpMul a2 (fpMul a4 a6)) (fpMul a3 (fpMul a1 a5)) := by simp only [fpMul_assoc]
                exact h6 ..)
            rw [fpSum_congr hp0 ha, fpSum_comm hp0]
          rw [fpSum_congr hp0 (fun x => fpSum_congr hp0 (fun y => hstep x y))]
          -- Swap (x, y) inside (i, j, k)
          rw [fpSum_congr hp0 (fun x => fpSum_comm hp0 _), fpSum_comm hp0]
          refine fpSum_congr hp0 (fun i => ?_)
          rw [fpSum_congr hp0 (fun x => fpSum_comm hp0 _), fpSum_comm hp0]
          refine fpSum_congr hp0 (fun j => ?_)
          rw [fpSum_congr hp0 (fun x => fpSum_comm hp0 _), fpSum_comm hp0]
          refine fpSum_congr hp0 (fun k => ?_)
          dsimp only [Trem]; rw [bilin_eq_double_sum, ← fpSum_mul_right]
          exact fpSum_congr hp0 (fun x => fpSum_mul_right hp0 _ _)
        exact hrhs.symm
      -- Key Rank Halving Bound: for EVERY u with P u, `matRank hp (sliceU Trem u) ≤ ρ0 / 2`!
      have hTrem_rank : ∀ u, P u → matRank hp (sliceU hp0 Trem u) ≤ ρ0 / 2 := by
        intro u hu
        let s := matRank hp (sliceU hp0 Trem u)
        rcases matRank_hasBiorthogonal hp (sliceU hp0 Trem u) with ⟨VA, ZB, hVAZB⟩
        -- Map VA, ZB through projV, projW to get biorthogonal vectors in ker(M0ᵀ) × ker(M0) for sliceU T u!
        let A : Fin s → Vec p n2 := fun q => projV (VA q)
        let B : Fin s → Vec p n3 := fun q => projW (ZB q)
        have hAB : ∀ q1 q2, bilin hp0 (sliceU hp0 T u) (A q1) (B q2) =
            if q1 = q2 then fpOne hp.1 else fpZero hp0 := by
          intro q1 q2
          rw [← hTrem_eval u (VA q1) (ZB q2), evalT3_eq_bilin_sliceU]
          exact hVAZB q1 q2
        have hhalf := schur_complement_halving hp M0 (sliceU hp0 T u) V0 Z0 hbio0 A B
          (fun q w => hprojV_ker (VA q) w)
          (fun q v => hprojW_ker v (ZB q))
          hAB
        have hrM : matRank hp (sliceU hp0 T u) ≤ ρ0 := hρ0_max u hu
        have hrSum : matRank hp (matAdd M0 (sliceU hp0 T u)) ≤ ρ0 := by
          rw [← sliceU_add hp0 T u0 u]
          exact hρ0_max (vadd u0 u) (hPadd u0 u hu0 hu)
        omega
      -- Apply strong induction IH on `ρ0 / 2 < ρ`!
      have hlt_ρ : ρ0 / 2 < ρ := by
        have hρ0_pos' : 1 ≤ ρ0 := hρ0_pos
        omega
      obtain ⟨a', b', hab', β', C', γ', D', hrem_dec⟩ :=
        ih (ρ0 / 2) hlt_ρ Trem P hPadd hTrem_rank
      -- Now combine the `ρ0` V-slices + `ρ0` W-slices from `projV`/`projW` with `(a', b')` from `Trem`!
      let β_all : Fin (ρ0 + a') → Vec p n2 := fun idx =>
        if h : idx.val < ρ0 then colM0 ⟨idx.val, h⟩ else β' ⟨idx.val - ρ0, by omega⟩
      let C_all : Fin (ρ0 + a') → Mat p n1 n3 := fun idx =>
        if h : idx.val < ρ0 then
          fun i k => bilin hp0 (sliceU hp0 T (vbasis hp.1 i)) (V0 ⟨idx.val, h⟩) (vbasis hp.1 k)
        else C' ⟨idx.val - ρ0, by omega⟩
      let γ_all : Fin (ρ0 + b') → Vec p n3 := fun idx =>
        if h : idx.val < ρ0 then rowM0 ⟨idx.val, h⟩ else γ' ⟨idx.val - ρ0, by omega⟩
      let D_all : Fin (ρ0 + b') → Mat p n1 n2 := fun idx =>
        if h : idx.val < ρ0 then
          fun i j => bilin hp0 (sliceU hp0 T (vbasis hp.1 i)) (projV (vbasis hp.1 j)) (Z0 ⟨idx.val, h⟩)
        else D' ⟨idx.val - ρ0, by omega⟩
      refine ⟨ρ0 + a', ρ0 + b', by omega, β_all, C_all, γ_all, D_all, fun u hu v w => ?_⟩
      -- Helper: bilinear evaluation of C_all (k < ρ0) equals T(u, V0 k, w)!
      have hC_eval : ∀ k : Fin ρ0,
          bilin hp0 (C_all ⟨k.val, by omega⟩) u w = bilin hp0 (sliceU hp0 T u) (V0 k) w := by
        intro k
        simp only [C_all, k.isLt, ↓reduceDIte]
        rw [bilin_eq_double_sum, bilin_eq_double_sum]
        have hsu : ∀ x y, sliceU hp0 T u x y = fpSum hp0 (fun i => fpMul (u i) (sliceU hp0 T (vbasis hp.1 i) x y)) := by
          intro x y; unfold sliceU
          refine fpSum_congr hp0 (fun i => ?_)
          rw [fpSum_single hp0 i _ (fun i' hi' => by simp [vbasis, hi', fpMul_zero hp0])]
          simp [vbasis, fpMul_one hp.1, fpMul_comm]
        have h1 : ∀ i j, fpMul (u i) (fpMul (bilin hp0 (sliceU hp0 T (vbasis hp.1 i)) (V0 k) (vbasis hp.1 j)) (w j)) =
            fpSum hp0 (fun x => fpMul (V0 k x) (fpMul (fpMul (u i) (sliceU hp0 T (vbasis hp.1 i) x j)) (w j))) := by
          intro i j
          have hb : bilin hp0 (sliceU hp0 T (vbasis hp.1 i)) (V0 k) (vbasis hp.1 j) =
              fpSum hp0 (fun x => fpMul (V0 k x) (sliceU hp0 T (vbasis hp.1 i) x j)) := by
            unfold bilin vdot matMulVec
            exact fpSum_congr hp0 (fun x => by rw [vdot_basis_right hp.1])
          rw [hb, ← fpSum_mul_right, ← fpSum_mul_left]
          exact fpSum_congr hp0 (fun x => by
            calc fpMul (u i) (fpMul (fpMul (V0 k x) (sliceU hp0 T (vbasis hp.1 i) x j)) (w j))
                = fpMul (fpMul (u i) (fpMul (V0 k x) (sliceU hp0 T (vbasis hp.1 i) x j))) (w j) := (fpMul_assoc ..).symm
              _ = fpMul (fpMul (V0 k x) (fpMul (u i) (sliceU hp0 T (vbasis hp.1 i) x j))) (w j) := by
                    congr 1; rw [← fpMul_assoc (u i), fpMul_comm (u i) (V0 k x), fpMul_assoc]
              _ = fpMul (V0 k x) (fpMul (fpMul (u i) (sliceU hp0 T (vbasis hp.1 i) x j)) (w j)) := fpMul_assoc ..)
        rw [fpSum_congr hp0 (fun i => fpSum_congr hp0 (fun j => h1 i j)),
            fpSum_congr hp0 (fun i => fpSum_comm hp0 _), fpSum_comm hp0]
        refine fpSum_congr hp0 (fun x => ?_)
        rw [fpSum_comm hp0]
        refine fpSum_congr hp0 (fun j => ?_)
        rw [hsu x j, ← fpSum_mul_right, ← fpSum_mul_left]
      have hD_eval : ∀ k : Fin ρ0,
          bilin hp0 (D_all ⟨k.val, by omega⟩) u v = bilin hp0 (sliceU hp0 T u) (projV v) (Z0 k) := by
        intro k
        simp only [D_all, k.isLt, ↓reduceDIte]
        have hprojV_lin : ∀ x, projV v x = fpSum hp0 (fun j => fpMul (v j) (projV (vbasis hp.1 j) x)) := by
          intro x; unfold projV
          have h1 : v x = fpSum hp0 (fun j => fpMul (v j) (vbasis hp.1 j x)) := by
            rw [fpSum_single hp0 x _ (fun j hj => by
              have hne : x ≠ j := hj.symm; simp [vbasis, hne, fpMul_zero hp0])]
            simp [vbasis, fpMul_one hp.1]
          rw [h1]
          have h2 : fpSum hp0 (fun r => fpMul (vdot hp0 v (colM0 r)) (V0 r x)) =
              fpSum hp0 (fun j => fpMul (v j) (fpSum hp0 (fun r => fpMul (vdot hp0 (vbasis hp.1 j) (colM0 r)) (V0 r x)))) := by
            have h3 : ∀ r, fpMul (vdot hp0 v (colM0 r)) (V0 r x) =
                fpSum hp0 (fun j => fpMul (v j) (fpMul (colM0 r j) (V0 r x))) := by
              intro r; unfold vdot; rw [← fpSum_mul_right]; exact fpSum_congr hp0 (fun j => fpMul_assoc ..)
            rw [fpSum_congr hp0 h3, fpSum_comm hp0]
            exact fpSum_congr hp0 (fun j => by rw [← fpSum_mul_left]; exact fpSum_congr hp0 (fun r => by rw [vdot_basis_left hp.1]))
          rw [h2, ← fpSum_sub]
          exact fpSum_congr hp0 (fun j => (fpMul_sub hp0 _ _ _).symm)
        have hsu : ∀ x y, sliceU hp0 T u x y = fpSum hp0 (fun i => fpMul (u i) (sliceU hp0 T (vbasis hp.1 i) x y)) := by
          intro x y; unfold sliceU
          refine fpSum_congr hp0 (fun i => ?_)
          rw [fpSum_single hp0 i _ (fun i' hi' => by simp [vbasis, hi', fpMul_zero hp0])]
          simp [vbasis, fpMul_one hp.1, fpMul_comm]
        rw [bilin_eq_double_sum, bilin_eq_double_sum]
        have hR : fpSum hp0 (fun x => fpSum hp0 (fun y => fpMul (projV v x) (fpMul (sliceU hp0 T u x y) (Z0 k y)))) =
            fpSum hp0 (fun i => fpSum hp0 (fun j =>
              fpMul (u i) (fpMul (bilin hp0 (sliceU hp0 T (vbasis hp.1 i)) (projV (vbasis hp.1 j)) (Z0 k)) (v j)))) := by
          have h1 : ∀ x y, fpMul (projV v x) (fpMul (sliceU hp0 T u x y) (Z0 k y)) =
              fpSum hp0 (fun i => fpSum hp0 (fun j =>
                fpMul (u i) (fpMul (fpMul (projV (vbasis hp.1 j) x) (fpMul (sliceU hp0 T (vbasis hp.1 i) x y) (Z0 k y))) (v j)))) := by
            intro x y
            rw [hprojV_lin x, hsu x y, ← fpSum_mul_right]
            have ha : ∀ j, fpMul (fpMul (v j) (projV (vbasis hp.1 j) x))
                (fpMul (fpSum hp0 (fun i => fpMul (u i) (sliceU hp0 T (vbasis hp.1 i) x y))) (Z0 k y)) =
                fpSum hp0 (fun i => fpMul (u i) (fpMul (fpMul (projV (vbasis hp.1 j) x)
                  (fpMul (sliceU hp0 T (vbasis hp.1 i) x y) (Z0 k y))) (v j))) := by
              intro j; rw [← fpSum_mul_right, ← fpSum_mul_left]
              exact fpSum_congr hp0 (fun i => by
                calc fpMul (fpMul (v j) (projV (vbasis hp.1 j) x)) (fpMul (fpMul (u i) (sliceU hp0 T (vbasis hp.1 i) x y)) (Z0 k y))
                    = fpMul (v j) (fpMul (projV (vbasis hp.1 j) x) (fpMul (u i) (fpMul (sliceU hp0 T (vbasis hp.1 i) x y) (Z0 k y)))) := by simp only [fpMul_assoc]
                  _ = fpMul (v j) (fpMul (u i) (fpMul (projV (vbasis hp.1 j) x) (fpMul (sliceU hp0 T (vbasis hp.1 i) x y) (Z0 k y)))) := by
                      congr 1; rw [← fpMul_assoc _ (u i), fpMul_comm _ (u i), fpMul_assoc]
                  _ = fpMul (u i) (fpMul (v j) (fpMul (projV (vbasis hp.1 j) x) (fpMul (sliceU hp0 T (vbasis hp.1 i) x y) (Z0 k y)))) := by
                      rw [← fpMul_assoc (v j) (u i), fpMul_comm (v j) (u i), fpMul_assoc]
                  _ = fpMul (u i) (fpMul (fpMul (projV (vbasis hp.1 j) x) (fpMul (sliceU hp0 T (vbasis hp.1 i) x y) (Z0 k y))) (v j)) := by
                      congr 1; rw [fpMul_comm (v j)])
            rw [fpSum_congr hp0 ha, fpSum_comm hp0]
          rw [fpSum_congr hp0 (fun x => fpSum_congr hp0 (fun y => h1 x y)),
              fpSum_congr hp0 (fun x => fpSum_comm hp0 _), fpSum_comm hp0]
          refine fpSum_congr hp0 (fun i => ?_)
          rw [fpSum_congr hp0 (fun x => fpSum_comm hp0 _), fpSum_comm hp0]
          refine fpSum_congr hp0 (fun j => ?_)
          rw [bilin_eq_double_sum, ← fpSum_mul_right, ← fpSum_mul_left]
          refine fpSum_congr hp0 (fun x => ?_)
          rw [← fpSum_mul_right, ← fpSum_mul_left]
        exact hR.symm
      -- Split RHS sums into (first ρ0) + (remainder a'/b')!
      rw [fpSum_fin_add hp0, fpSum_fin_add hp0]
      have hβ_rem : fpSum hp0 (fun idx : Fin a' => fpMul (vdot hp0 (β_all ⟨ρ0 + idx.val, by omega⟩) v)
          (bilin hp0 (C_all ⟨ρ0 + idx.val, by omega⟩) u w)) =
          fpSum hp0 (fun idx : Fin a' => fpMul (vdot hp0 (β' idx) v) (bilin hp0 (C' idx) u w)) :=
        fpSum_congr hp0 (fun idx => by
          have hnot : ¬ (ρ0 + idx.val < ρ0) := by omega
          simp only [β_all, C_all, hnot, ↓reduceDIte, Nat.add_sub_cancel_left])
      have hγ_rem : fpSum hp0 (fun idx : Fin b' => fpMul (vdot hp0 (γ_all ⟨ρ0 + idx.val, by omega⟩) w)
          (bilin hp0 (D_all ⟨ρ0 + idx.val, by omega⟩) u v)) =
          fpSum hp0 (fun idx : Fin b' => fpMul (vdot hp0 (γ' idx) w) (bilin hp0 (D' idx) u v)) :=
        fpSum_congr hp0 (fun idx => by
          have hnot : ¬ (ρ0 + idx.val < ρ0) := by omega
          simp only [γ_all, D_all, hnot, ↓reduceDIte, Nat.add_sub_cancel_left])
      have hβ_top : fpSum hp0 (fun k : Fin ρ0 => fpMul (vdot hp0 (β_all ⟨k.val, by omega⟩) v)
          (bilin hp0 (C_all ⟨k.val, by omega⟩) u w)) =
          bilin hp0 (sliceU hp0 T u) (fun x => fpSum hp0 (fun k => fpMul (vdot hp0 v (colM0 k)) (V0 k x))) w := by
        have hdot_comm : ∀ k : Fin ρ0, vdot hp0 (colM0 k) v = vdot hp0 v (colM0 k) :=
          fun k => fpSum_congr hp0 (fun x => fpMul_comm _ _)
        have hsumV : ∀ (c : Fin ρ0 → Fin p),
            bilin hp0 (sliceU hp0 T u) (fun x => fpSum hp0 (fun k => fpMul (c k) (V0 k x))) w =
            fpSum hp0 (fun k => fpMul (c k) (bilin hp0 (sliceU hp0 T u) (V0 k) w)) := by
          intro c; rw [bilin_eq_double_sum]
          have h1 : ∀ x y, fpMul (fpSum hp0 (fun k => fpMul (c k) (V0 k x))) (fpMul (sliceU hp0 T u x y) (w y)) =
              fpSum hp0 (fun k => fpMul (c k) (fpMul (V0 k x) (fpMul (sliceU hp0 T u x y) (w y)))) := by
            intro x y; rw [← fpSum_mul_right]; exact fpSum_congr hp0 (fun k => fpMul_assoc ..)
          rw [fpSum_congr hp0 (fun x => fpSum_congr hp0 (fun y => h1 x y)),
              fpSum_congr hp0 (fun x => fpSum_comm hp0 _), fpSum_comm hp0]
          refine fpSum_congr hp0 (fun k => ?_)
          rw [bilin_eq_double_sum, ← fpSum_mul_left]
          exact fpSum_congr hp0 (fun x => fpSum_mul_left hp0 _ _)
        rw [hsumV]
        refine fpSum_congr hp0 (fun k => ?_)
        rw [hC_eval k]; simp only [β_all, k.isLt, ↓reduceDIte, hdot_comm]
      have hγ_top : fpSum hp0 (fun k : Fin ρ0 => fpMul (vdot hp0 (γ_all ⟨k.val, by omega⟩) w)
          (bilin hp0 (D_all ⟨k.val, by omega⟩) u v)) =
          bilin hp0 (sliceU hp0 T u) (projV v) (fun y => fpSum hp0 (fun k => fpMul (vdot hp0 (rowM0 k) w) (Z0 k y))) := by
        have hsumZ : ∀ (c : Fin ρ0 → Fin p),
            bilin hp0 (sliceU hp0 T u) (projV v) (fun y => fpSum hp0 (fun k => fpMul (c k) (Z0 k y))) =
            fpSum hp0 (fun k => fpMul (c k) (bilin hp0 (sliceU hp0 T u) (projV v) (Z0 k))) := by
          intro c; rw [bilin_eq_double_sum]
          have h1 : ∀ x y, fpMul (projV v x) (fpMul (sliceU hp0 T u x y) (fpSum hp0 (fun k => fpMul (c k) (Z0 k y)))) =
              fpSum hp0 (fun k => fpMul (c k) (fpMul (projV v x) (fpMul (sliceU hp0 T u x y) (Z0 k y)))) := by
            intro x y; rw [← fpSum_mul_left, ← fpSum_mul_left]
            exact fpSum_congr hp0 (fun k => by
              rw [← fpMul_assoc (sliceU hp0 T u x y), fpMul_comm (sliceU hp0 T u x y) (c k), fpMul_assoc (c k),
                  ← fpMul_assoc (projV v x), fpMul_comm (projV v x) (c k), fpMul_assoc (c k)])
          rw [fpSum_congr hp0 (fun x => fpSum_congr hp0 (fun y => h1 x y)),
              fpSum_congr hp0 (fun x => fpSum_comm hp0 _), fpSum_comm hp0]
          refine fpSum_congr hp0 (fun k => ?_)
          rw [bilin_eq_double_sum, ← fpSum_mul_left]
          exact fpSum_congr hp0 (fun x => fpSum_mul_left hp0 _ _)
        rw [hsumZ]
        refine fpSum_congr hp0 (fun k => ?_)
        rw [hD_eval k]; simp only [γ_all, k.isLt, ↓reduceDIte]
      rw [hβ_top, hβ_rem, hγ_top, hγ_rem]
      -- Re-group `(top1 + rem1) + (top2 + rem2) = top1 + (top2 + (rem1 + rem2))`!
      rw [fpAdd_assoc, ← fpAdd_assoc (fpSum hp0 (fun idx : Fin a' => fpMul (vdot hp0 (β' idx) v) (bilin hp0 (C' idx) u w))),
          fpAdd_comm (fpSum hp0 (fun idx : Fin a' => fpMul (vdot hp0 (β' idx) v) (bilin hp0 (C' idx) u w))),
          fpAdd_assoc (bilin hp0 (sliceU hp0 T u) (projV v) _)]
      rw [← hrem_dec u hu v w, hTrem_eval u v w]
      -- Now use `v = v_proj_part + projV v` and `w = w_proj_part + projW w`!
      have hw_split : w = vadd (fun y => fpSum hp0 (fun k => fpMul (vdot hp0 (rowM0 k) w) (Z0 k y))) (projW w) := by
        funext y; unfold vadd projW; rw [fpAdd_comm]; exact (fpSub_add_cancel hp0 _ _).symm
      have hv_split : v = vadd (fun x => fpSum hp0 (fun k => fpMul (vdot hp0 v (colM0 k)) (V0 k x))) (projV v) := by
        funext x; unfold vadd projV; rw [fpAdd_comm]; exact (fpSub_add_cancel hp0 _ _).symm
      rw [← bilin_add_right, ← hw_split, ← bilin_add_left, ← hv_split, evalT3_eq_bilin_sliceU]

/-! ### Part 8: Lifting from Subspace `U' = ker(T⟨v₀⟩)` to Full Space `U × V × W` (MASTER CROWN THEOREM!) -/

/-- **CROWN THEOREM P1 (`OP-14B` / `B19` / `F04` / `F09` / `M04` — FIRST ZERO-MATHLIB LEAN 4
    UNCONDITIONAL LINEAR REVERSE ANALYTIC-TO-PARTITION/SLICE RANK THEOREM OVER EVERY PRIME FIELD `𝔽_p`!):**
    For EVERY prime `p ≥ 2`, EVERY `n₁, n₂, n₃ : Nat`, EVERY trilinear form
    `T : 𝔽_p^{n₁} × 𝔽_p^{n₂} × 𝔽_p^{n₃} → 𝔽_p`, and EVERY `r : Nat` with
      `p^{n₁ + n₂} ≤ p^r · |Z(T)|`  (i.e. `arank(T) ≤ r`),
    `T` admits an explicit slice/partition-rank decomposition of size:
      - `≤ 9 * r + 8`  for EVERY odd prime `p ≥ 3` (ZERO logarithmic factor, linear degree `D = 1`!),
      - `≤ 9 * r + 16` for EVERY prime `p ≥ 2` (including `𝔽_2`!)! -/
theorem linear_reverse_analytic_to_partition_rank_all_primes
    {p n1 n2 n3 r : Nat} (hp : IsPrime p) (T : Tensor3 p n1 n2 n3)
    (hbias : p ^ (n1 + n2) ≤ p ^ r * zeroSetCard (by have := hp.1; omega) T) :
    HasSliceRankLe (by have := hp.1; omega) T (if 3 ≤ p then 9 * r + 8 else 9 * r + 16) := by
  have hp0 : 0 < p := by have := hp.1; omega
  -- Step 1: Lampert Lemma 2.2 gives v0 with codim(U') = rk(T⟨v0⟩) ≤ r and exponential rank tail!
  obtain ⟨v0, hrk_v0, htail⟩ := lampert_lemma_2_2 hp T hbias
  let t := if 3 ≤ p then r + 1 else r + 2
  -- Step 2: Additive cover G + G = U' gives ∀ u ∈ U', rk(T[u]) ≤ 2*t!
  have hunif : ∀ u, inZeroSetBool hp0 T u v0 = true → matRank hp (sliceU hp0 T u) ≤ 2 * t :=
    lampert_subspace_uniform_rank_ceiling hp T v0 htail
  -- Step 3: Decompose U = U_perp ⊕ U' using exact Schur peeling of Mv := matT (sliceV T v0)!
  -- Note U' = ker(Mv) has codimension c = matRank Mv = matRank (sliceV T v0) ≤ r!
  let Mv := matT (sliceV hp0 T v0)
  obtain ⟨c, Vv, Zv, hbiov, hdecv⟩ := schur_peel_by_rows hp n3 Mv (by
    unfold nonzeroRowCount; exact Nat.le_trans (List.length_filter_le _ _) (by simp))
  have hc_le : c ≤ r := by
    have hceq : c = matRank hp Mv := (matRank_eq_of_both hp
      ⟨fun k => matMulVec hp0 Mv (Zv k), fun k => matMulVec hp0 (matT Mv) (Vv k), hdecv⟩
      ⟨Vv, Zv, hbiov⟩).symm
    rw [hceq, matRank_transpose_eq hp (sliceV hp0 T v0)]
    exact hrk_v0
  -- Define projection projU : Vec p n1 → U' = ker(Mv) by projU u := u - ∑_{k < c} ⟨Vv k, Mv u⟩ · Zv k!
  let rowMv : Fin c → Vec p n1 := fun k => matMulVec hp0 (matT Mv) (Vv k)
  let projU : Vec p n1 → Vec p n1 := fun u i =>
    fpSub (u i) (fpSum hp0 (fun k : Fin c => fpMul (vdot hp0 (rowMv k) u) (Zv k i)))
  have hrowMv_bilin : ∀ k u, vdot hp0 (rowMv k) u = bilin hp0 Mv (Vv k) u := by
    intro k u; unfold rowMv bilin vdot matMulVec matT
    dsimp only [vdot]
    have h1 : ∀ i, fpMul (fpSum hp0 (fun j => fpMul (Mv j i) (Vv k j))) (u i) =
        fpSum hp0 (fun j => fpMul (Vv k j) (fpMul (Mv j i) (u i))) := by
      intro i; rw [← fpSum_mul_right]
      exact fpSum_congr hp0 (fun j => by rw [fpMul_comm (Mv j i) (Vv k j), fpMul_assoc])
    rw [fpSum_congr hp0 h1, fpSum_comm hp0]
    exact fpSum_congr hp0 (fun j => fpSum_mul_left hp0 (Vv k j) _)
  have hprojU_ker : ∀ u, inZeroSetBool hp0 T (projU u) v0 = true := by
    intro u
    rw [inZeroSet_iff_ker_sliceV, inKerBool_iff]
    intro j
    unfold matMulVec vdot
    have hexp : fpSum hp0 (fun i => fpMul (Mv j i) (projU u i)) =
        fpSum hp0 (fun k => fpMul (matMulVec hp0 Mv (Zv k) j) (vdot hp0 (rowMv k) (projU u))) := by
      have h1 : ∀ i, fpMul (Mv j i) (projU u i) =
          fpSum hp0 (fun k => fpMul (matMulVec hp0 Mv (Zv k) j) (fpMul (rowMv k i) (projU u i))) := by
        intro i; rw [hdecv j i, ← fpSum_mul_right]; exact fpSum_congr hp0 (fun k => fpMul_assoc ..)
      rw [fpSum_congr hp0 h1, fpSum_comm hp0]
      exact fpSum_congr hp0 (fun k => fpSum_mul_left hp0 _ _)
    rw [hexp, fpSum_congr hp0 (g := fun _ => fpZero hp0) (fun k => ?_), fpSum_zero]
    have hdot0 : vdot hp0 (rowMv k) (projU u) = fpZero hp0 := by
      have h2 : fpSum hp0 (fun i => fpMul (rowMv k i) (fpSum hp0 (fun k' => fpMul (vdot hp0 (rowMv k') u) (Zv k' i)))) =
          fpSum hp0 (fun k' => fpMul (vdot hp0 (rowMv k') u) (bilin hp0 Mv (Vv k) (Zv k'))) := by
        have h3 : ∀ i, fpMul (rowMv k i) (fpSum hp0 (fun k' => fpMul (vdot hp0 (rowMv k') u) (Zv k' i))) =
            fpSum hp0 (fun k' => fpMul (vdot hp0 (rowMv k') u) (fpMul (rowMv k i) (Zv k' i))) := by
          intro i; rw [← fpSum_mul_left]
          exact fpSum_congr hp0 (fun k' => by rw [← fpMul_assoc, fpMul_comm (rowMv k i), fpMul_assoc])
        rw [fpSum_congr hp0 h3, fpSum_comm hp0]
        refine fpSum_congr hp0 (fun k' => ?_)
        rw [← hrowMv_bilin k (Zv k')]
        exact fpSum_mul_left hp0 (vdot hp0 (rowMv k') u) _
      show fpSum hp0 (fun i => fpMul (rowMv k i) (projU u i)) = fpZero hp0
      dsimp only [projU]
      rw [fpSum_congr hp0 (fun i => fpMul_sub hp0 _ _ _), fpSum_sub hp0, h2,
          fpSum_single hp0 k _ (fun k' hk' => by rw [hbiov k k']; have : k ≠ k' := hk'.symm; simp [this, fpMul_zero hp0]),
          hbiov k k]
      simp only [↓reduceIte, fpMul_one hp.1]
      exact fpSub_self hp0 _
    rw [hdot0, fpMul_zero hp0]
  -- Step 4: Apply Schur-Complement Halving Slice-Rank Bound on `U'` (`≤ 4 * (2*t) = 8*t` slices)!
  have hU'_add : ∀ u1 u2, inZeroSetBool hp0 T u1 v0 = true → inZeroSetBool hp0 T u2 v0 = true →
      inZeroSetBool hp0 T (vadd u1 u2) v0 = true := by
    intro u1 u2 h1 h2
    rw [inZeroSet_iff_ker_sliceV, inKerBool_iff] at h1 h2 ⊢
    intro j
    have hlin : matMulVec hp0 Mv (vadd u1 u2) j = fpAdd (matMulVec hp0 Mv u1 j) (matMulVec hp0 Mv u2 j) := by
      unfold matMulVec vdot vadd; rw [← fpSum_add]; exact fpSum_congr hp0 (fun i => fpMul_add ..)
    rw [hlin, h1 j, h2 j, fpAdd_zero]
  obtain ⟨b, d, hbd, β, C, γ, D, hdec_U'⟩ :=
    slice_rank_bounded_subspace_halving hp (2 * t) T (fun u => inZeroSetBool hp0 T u v0 = true) hU'_add hunif
  -- Step 5: Pull C, D back through `projU` (still linear in u!) and add the `c ≤ r` U-slices `⟨rowMv k, u⟩ · T[Zv k]`!
  let C' : Fin b → Mat p n1 n3 := fun idx i k => bilin hp0 (C idx) (projU (vbasis hp.1 i)) (vbasis hp.1 k)
  let D' : Fin d → Mat p n1 n2 := fun idx i j => bilin hp0 (D idx) (projU (vbasis hp.1 i)) (vbasis hp.1 j)
  have hprojU_lin : ∀ u i, projU u i = fpSum hp0 (fun x => fpMul (u x) (projU (vbasis hp.1 x) i)) := by
    intro u i; unfold projU
    have h1 : u i = fpSum hp0 (fun x => fpMul (u x) (vbasis hp.1 x i)) := by
      rw [fpSum_single hp0 i _ (fun x hx => by
        have hne : i ≠ x := hx.symm; simp [vbasis, hne, fpMul_zero hp0])]
      simp [vbasis, fpMul_one hp.1]
    rw [h1]
    have h2 : fpSum hp0 (fun k => fpMul (vdot hp0 (rowMv k) u) (Zv k i)) =
        fpSum hp0 (fun x => fpMul (u x) (fpSum hp0 (fun k => fpMul (vdot hp0 (rowMv k) (vbasis hp.1 x)) (Zv k i)))) := by
      have h3 : ∀ k, fpMul (vdot hp0 (rowMv k) u) (Zv k i) =
          fpSum hp0 (fun x => fpMul (u x) (fpMul (rowMv k x) (Zv k i))) := by
        intro k; unfold vdot; rw [← fpSum_mul_right]
        exact fpSum_congr hp0 (fun x => by rw [fpMul_comm (rowMv k x) (u x), fpMul_assoc])
      rw [fpSum_congr hp0 h3, fpSum_comm hp0]
      exact fpSum_congr hp0 (fun x => by rw [← fpSum_mul_left]; exact fpSum_congr hp0 (fun k => by rw [vdot_basis_right hp.1]))
    rw [h2, ← fpSum_sub]
    exact fpSum_congr hp0 (fun x => (fpMul_sub hp0 _ _ _).symm)
  have hpull_bilin : ∀ {m : Nat} (A : Mat p n1 m) (u : Vec p n1) (w : Vec p m),
      bilin hp0 (fun i k => bilin hp0 A (projU (vbasis hp.1 i)) (vbasis hp.1 k)) u w =
      bilin hp0 A (projU u) w := by
    intro m A u w
    rw [bilin_eq_double_sum, bilin_eq_double_sum]
    have h1 : ∀ i k, fpMul (u i) (fpMul (bilin hp0 A (projU (vbasis hp.1 i)) (vbasis hp.1 k)) (w k)) =
        fpSum hp0 (fun x => fpMul (fpMul (u i) (projU (vbasis hp.1 i) x)) (fpMul (A x k) (w k))) := by
      intro i k
      have hb : bilin hp0 A (projU (vbasis hp.1 i)) (vbasis hp.1 k) =
          fpSum hp0 (fun x => fpMul (projU (vbasis hp.1 i) x) (A x k)) := by
        unfold bilin vdot matMulVec
        exact fpSum_congr hp0 (fun x => by rw [vdot_basis_right hp.1])
      rw [hb, ← fpSum_mul_right, ← fpSum_mul_left]
      exact fpSum_congr hp0 (fun x => by rw [fpMul_assoc, fpMul_assoc])
    rw [fpSum_congr hp0 (fun i => fpSum_congr hp0 (fun k => h1 i k)),
        fpSum_congr hp0 (fun i => fpSum_comm hp0 _), fpSum_comm hp0]
    refine fpSum_congr hp0 (fun x => ?_)
    rw [fpSum_comm hp0]
    refine fpSum_congr hp0 (fun k => ?_)
    rw [hprojU_lin u x, ← fpSum_mul_right]
  have hbound_final : c + b + d ≤ (if 3 ≤ p then 9 * r + 8 else 9 * r + 16) := by
    by_cases hp3 : 3 ≤ p
    · dsimp only [t] at hbd; simp only [hp3, ↓reduceIte] at hbd ⊢; omega
    · dsimp only [t] at hbd; simp only [hp3, ↓reduceIte] at hbd ⊢; omega
  refine ⟨c, b, d, hbound_final, rowMv, fun k => sliceU hp0 T (Zv k), β, C', γ, D', fun u v w => ?_⟩
  -- Rewrite C' and D' back to C (projU u) and D (projU u)!
  have hC' : fpSum hp0 (fun idx => fpMul (vdot hp0 (β idx) v) (bilin hp0 (C' idx) u w)) =
      fpSum hp0 (fun idx => fpMul (vdot hp0 (β idx) v) (bilin hp0 (C idx) (projU u) w)) :=
    fpSum_congr hp0 (fun idx => by rw [hpull_bilin])
  have hD' : fpSum hp0 (fun idx => fpMul (vdot hp0 (γ idx) w) (bilin hp0 (D' idx) u v)) =
      fpSum hp0 (fun idx => fpMul (vdot hp0 (γ idx) w) (bilin hp0 (D idx) (projU u) v)) :=
    fpSum_congr hp0 (fun idx => by rw [hpull_bilin])
  rw [hC', hD', fpAdd_assoc, ← hdec_U' (projU u) (hprojU_ker u) v w]
  -- Now combine `∑_k ⟨rowMv k, u⟩ · T(Zv k, v, w) + T(projU u, v, w) = T(u, v, w)`!
  have hU_sum : fpSum hp0 (fun k : Fin c => fpMul (vdot hp0 (rowMv k) u) (bilin hp0 (sliceU hp0 T (Zv k)) v w)) =
      evalT3 hp0 T (fun i => fpSum hp0 (fun k => fpMul (vdot hp0 (rowMv k) u) (Zv k i))) v w := by
    rw [evalT3_eq_bilin_sliceU]
    rw [bilin_eq_double_sum]
    have hsu : ∀ x y, sliceU hp0 T (fun i => fpSum hp0 (fun k => fpMul (vdot hp0 (rowMv k) u) (Zv k i))) x y =
        fpSum hp0 (fun k => fpMul (vdot hp0 (rowMv k) u) (sliceU hp0 T (Zv k) x y)) := by
      intro x y; unfold sliceU
      have h1 : ∀ i, fpMul (T i x y) (fpSum hp0 (fun k => fpMul (vdot hp0 (rowMv k) u) (Zv k i))) =
          fpSum hp0 (fun k => fpMul (vdot hp0 (rowMv k) u) (fpMul (T i x y) (Zv k i))) := by
        intro i; rw [← fpSum_mul_left]
        exact fpSum_congr hp0 (fun k => by rw [← fpMul_assoc, fpMul_comm (T i x y), fpMul_assoc])
      rw [fpSum_congr hp0 h1, fpSum_comm hp0]
      exact fpSum_congr hp0 (fun k => fpSum_mul_left hp0 _ _)
    have h2 : ∀ x y, fpMul (v x) (fpMul (sliceU hp0 T (fun i => fpSum hp0 (fun k => fpMul (vdot hp0 (rowMv k) u) (Zv k i))) x y) (w y)) =
        fpSum hp0 (fun k => fpMul (vdot hp0 (rowMv k) u) (fpMul (v x) (fpMul (sliceU hp0 T (Zv k) x y) (w y)))) := by
      intro x y; rw [hsu x y, ← fpSum_mul_right, ← fpSum_mul_left]
      exact fpSum_congr hp0 (fun k => by
        calc fpMul (v x) (fpMul (fpMul (vdot hp0 (rowMv k) u) (sliceU hp0 T (Zv k) x y)) (w y))
            = fpMul (v x) (fpMul (vdot hp0 (rowMv k) u) (fpMul (sliceU hp0 T (Zv k) x y) (w y))) := by
                rw [fpMul_assoc (vdot hp0 (rowMv k) u)]
          _ = fpMul (vdot hp0 (rowMv k) u) (fpMul (v x) (fpMul (sliceU hp0 T (Zv k) x y) (w y))) := by
                rw [← fpMul_assoc (v x), fpMul_comm (v x) (vdot hp0 (rowMv k) u), fpMul_assoc])
    rw [fpSum_congr hp0 (fun x => fpSum_congr hp0 (fun y => h2 x y)),
        fpSum_congr hp0 (fun x => fpSum_comm hp0 _), fpSum_comm hp0]
    refine fpSum_congr hp0 (fun k => ?_)
    rw [bilin_eq_double_sum, ← fpSum_mul_left]
    exact fpSum_congr hp0 (fun x => (fpSum_mul_left hp0 _ _).symm)
  rw [hU_sum, evalT3_eq_bilin_sliceU, evalT3_eq_bilin_sliceU, evalT3_eq_bilin_sliceU, ← bilin_matAdd, ← sliceU_add]
  have hu_split : vadd (fun i => fpSum hp0 (fun k => fpMul (vdot hp0 (rowMv k) u) (Zv k i))) (projU u) = u := by
    funext i; unfold vadd projU; rw [fpAdd_comm]; exact fpSub_add_cancel hp0 _ _
  rw [hu_split]

/-- **LOVETT (2019) FORWARD BOUND (ZERO-FOURIER, ALL PRIMES `p ≥ 2`):**
    If a 3-tensor `T : 𝔽_p^{n₁} × 𝔽_p^{n₂} × 𝔽_p^{n₃} → 𝔽_p` has slice/partition rank `≤ s`,
    then `p^{n₁ + n₂} ≤ p^s · |Z(T)|` (i.e. `arank(T) ≤ srank(T) = prank(T)`). -/
theorem lovett_forward_slice_rank_bound
    {p n1 n2 n3 s : Nat} (hp : IsPrime p) (T : Tensor3 p n1 n2 n3)
    (hsr : HasSliceRankLe (by have := hp.1; omega) T s) :
    p ^ (n1 + n2) ≤ p ^ s * zeroSetCard (by have := hp.1; omega) T := by
  have hp0 : 0 < p := by have := hp.1; omega
  rcases hsr with ⟨a, b, c, habc, α, B, β, C, γ, D, hdec⟩
  -- Helper: any m × n matrix has rank ≤ m!
  have hrank_le_rows : ∀ {m n : Nat} (M : Mat p m n), matRank hp M ≤ m := by
    intro m n M
    apply matRank_le_of_hasRankLe hp
    refine ⟨fun k => vbasis hp.1 k, fun k => M k, fun i j => ?_⟩
    rw [fpSum_single hp0 i _ (fun k hk => by simp [vbasis, hk.symm, fpZero_mul hp0])]
    simp [vbasis, fpOne_mul hp.1]
  -- Let Mα : Mat p a n1 have rows α; then p^{n1} ≤ p^a * |ker Mα|!
  let Mα : Mat p a n1 := fun idx i => α idx i
  have hkerα : p ^ n1 ≤ p ^ a * cardVec (inKerBool hp0 Mα) := by
    have hrn := ker_card_mul_pow_rank hp Mα
    have hrl : matRank hp Mα ≤ a := hrank_le_rows Mα
    have hpow : p ^ (matRank hp Mα) ≤ p ^ a := Nat.pow_le_pow_right hp0 hrl
    have hmul := Nat.mul_le_mul_left (cardVec (inKerBool hp0 Mα)) hpow
    rw [hrn, Nat.mul_comm] at hmul; exact hmul
  -- For any u ∈ ker Mα, let M_u : Mat p (b + c) n2 stack β (rows 0..b-1) and D^T u (rows b..b+c-1)!
  have hfiber : ∀ u : Vec p n1, inKerBool hp0 Mα u = true →
      p ^ n2 ≤ p ^ (b + c) * ((allVecs p n2).filter (fun v => inZeroSetBool hp0 T u v)).length := by
    intro u hu
    rw [inKerBool_iff] at hu
    let Mu : Mat p (b + c) n2 := fun idx j =>
      if h : idx.val < b then β ⟨idx.val, h⟩ j
      else matMulVec hp0 (matT (D ⟨idx.val - b, by omega⟩)) u j
    have hrn := ker_card_mul_pow_rank hp Mu
    have hrl : matRank hp Mu ≤ b + c := hrank_le_rows Mu
    have hpow : p ^ (matRank hp Mu) ≤ p ^ (b + c) := Nat.pow_le_pow_right hp0 hrl
    have hker_le : cardVec (inKerBool hp0 Mu) ≤
        ((allVecs p n2).filter (fun v => inZeroSetBool hp0 T u v)).length := by
      refine list_nodup_len_le (list_nodup_filter _ (nodup_allVecs p n2)) (fun v hv => ?_)
      have hv_ker := (inKerBool_iff hp0 Mu v).mp (List.mem_filter.mp hv).2
      refine List.mem_filter.mpr ⟨mem_allVecs p n2 v, ?_⟩
      unfold inZeroSetBool
      rw [List.all_eq_true]
      intro k _
      simp only [beq_iff_eq]
      -- Show ∑_{i,j} T i j k · u_i · v_j = evalT3 T u v (e_k) = 0!
      have hev : fpSum hp0 (fun i => fpSum hp0 (fun j => fpMul (T i j k) (fpMul (u i) (v j)))) =
          evalT3 hp0 T u v (vbasis hp.1 k) := by
        unfold evalT3
        refine fpSum_congr hp0 (fun i => fpSum_congr hp0 (fun j => ?_))
        rw [fpSum_single hp0 k _ (fun k' hk' => by
          simp [vbasis, hk', fpMul_zero hp0])]
        simp [vbasis, fpMul_one hp.1]
      rw [hev, hdec u v (vbasis hp.1 k)]
      have hA0 : fpSum hp0 (fun idx : Fin a => fpMul (vdot hp0 (α idx) u) (bilin hp0 (B idx) v (vbasis hp.1 k))) = fpZero hp0 := by
        rw [fpSum_congr hp0 (g := fun _ => fpZero hp0) (fun idx => by
          have h0 : vdot hp0 (α idx) u = fpZero hp0 := hu idx
          rw [h0, fpZero_mul hp0]), fpSum_zero]
      have hB0 : fpSum hp0 (fun idx : Fin b => fpMul (vdot hp0 (β idx) v) (bilin hp0 (C idx) u (vbasis hp.1 k))) = fpZero hp0 := by
        rw [fpSum_congr hp0 (g := fun _ => fpZero hp0) (fun idx => by
          have h0 : matMulVec hp0 Mu v ⟨idx.val, by omega⟩ = fpZero hp0 := hv_ker ⟨idx.val, by omega⟩
          have hrow : matMulVec hp0 Mu v ⟨idx.val, by omega⟩ = vdot hp0 (β idx) v := by
            unfold matMulVec vdot; exact fpSum_congr hp0 (fun j => by simp [Mu, idx.isLt])
          rw [← hrow, h0, fpZero_mul hp0]), fpSum_zero]
      have hC0 : fpSum hp0 (fun idx : Fin c => fpMul (vdot hp0 (γ idx) (vbasis hp.1 k)) (bilin hp0 (D idx) u v)) = fpZero hp0 := by
        rw [fpSum_congr hp0 (g := fun _ => fpZero hp0) (fun idx => by
          have h0 : matMulVec hp0 Mu v ⟨b + idx.val, by omega⟩ = fpZero hp0 := hv_ker ⟨b + idx.val, by omega⟩
          have hrow : matMulVec hp0 Mu v ⟨b + idx.val, by omega⟩ = bilin hp0 (D idx) u v := by
            unfold matMulVec bilin vdot
            have h1 : ∀ j, fpMul (Mu ⟨b + idx.val, by omega⟩ j) (v j) =
                fpSum hp0 (fun i => fpMul (u i) (fpMul (D idx i j) (v j))) := by
              intro j
              have hnot : ¬ (b + idx.val < b) := by omega
              simp only [Mu, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, matMulVec, matT, vdot]
              rw [← fpSum_mul_right]
              exact fpSum_congr hp0 (fun i => by rw [fpMul_comm (D idx i j) (u i), fpMul_assoc])
            rw [fpSum_congr hp0 h1, fpSum_comm hp0]
            exact fpSum_congr hp0 (fun i => fpSum_mul_left hp0 (u i) _)
          rw [← hrow, h0, fpMul_zero hp0]), fpSum_zero]
      rw [hA0, hB0, hC0, fpAdd_zero, fpAdd_zero]
    have hmul1 : p ^ n2 ≤ p ^ (b + c) * cardVec (inKerBool hp0 Mu) := by
      have := Nat.mul_le_mul_left (cardVec (inKerBool hp0 Mu)) hpow
      rw [hrn, Nat.mul_comm] at this; exact this
    exact Nat.le_trans hmul1 (Nat.mul_le_mul_left _ hker_le)
  -- Sum hfiber over u ∈ ker Mα ⊆ allVecs p n1!
  have hsum_le : cardVec (inKerBool hp0 Mα) * p ^ n2 ≤ p ^ (b + c) * zeroSetCard hp0 T := by
    unfold cardVec zeroSetCard
    have haux : ∀ (L : List (Vec p n1)),
        (L.filter (inKerBool hp0 Mα)).length * p ^ n2 ≤
          p ^ (b + c) * (L.map (fun u => ((allVecs p n2).filter (fun v => inZeroSetBool hp0 T u v)).length)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons u us ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons, Nat.mul_add]
        cases hu : inKerBool hp0 Mα u with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
        | true =>
          simp only [↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul]
          have hf := hfiber u hu
          omega
    exact haux (allVecs p n1)
  have hmul_a : p ^ (n1 + n2) ≤ p ^ (a + b + c) * zeroSetCard hp0 T := by
    calc p ^ (n1 + n2)
        = p ^ n1 * p ^ n2 := Nat.pow_add p n1 n2
      _ ≤ (p ^ a * cardVec (inKerBool hp0 Mα)) * p ^ n2 := Nat.mul_le_mul_right _ hkerα
      _ = p ^ a * (cardVec (inKerBool hp0 Mα) * p ^ n2) := Nat.mul_assoc ..
      _ ≤ p ^ a * (p ^ (b + c) * zeroSetCard hp0 T) := Nat.mul_le_mul_left _ hsum_le
      _ = (p ^ a * p ^ (b + c)) * zeroSetCard hp0 T := (Nat.mul_assoc ..).symm
      _ = p ^ (a + (b + c)) * zeroSetCard hp0 T := by rw [← Nat.pow_add]
      _ = p ^ (a + b + c) * zeroSetCard hp0 T := by rw [Nat.add_assoc]
  exact Nat.le_trans hmul_a (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp0 habc))

/-- **BILATERAL LINEAR EQUIVALENCE OF ANALYTIC RANK & SLICE/PARTITION RANK (ALL PRIMES `p ≥ 2`):**
    Combining Lovett's forward bound with our Schur-complement halving reverse bound gives
    exact bilateral linear equivalence for ALL 3-tensors over EVERY prime field `𝔽_p` (`p ≥ 2`)! -/
theorem bilateral_analytic_partition_rank_equivalence
    {p n1 n2 n3 : Nat} (hp : IsPrime p) (T : Tensor3 p n1 n2 n3) :
    (∀ s : Nat, HasSliceRankLe (by have := hp.1; omega) T s →
      p ^ (n1 + n2) ≤ p ^ s * zeroSetCard (by have := hp.1; omega) T) ∧
    (∀ r : Nat, p ^ (n1 + n2) ≤ p ^ r * zeroSetCard (by have := hp.1; omega) T →
      HasSliceRankLe (by have := hp.1; omega) T (if 3 ≤ p then 9 * r + 8 else 9 * r + 16)) :=
  ⟨fun _ hsr => lovett_forward_slice_rank_bound hp T hsr,
   fun _ hbias => linear_reverse_analytic_to_partition_rank_all_primes hp T hbias⟩

/-! ### Part 9: Non-Vacuity & Sharp Concrete Witness on `𝔽_2^2 × 𝔽_2^2 × 𝔽_2^2` -/

theorem isPrime_2 : IsPrime 2 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 2 := Nat.le_of_dvd (by decide) hd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
  omega

theorem isPrime_3 : IsPrime 3 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 3 := Nat.le_of_dvd (by decide) hd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl
  · left; rfl
  · exfalso; rcases hd with ⟨k, hk⟩; omega
  · right; rfl

theorem isPrime_5 : IsPrime 5 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 5 := Nat.le_of_dvd (by decide) hd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 by omega) with rfl | rfl | rfl | rfl | rfl
  · left; rfl
  · exfalso; rcases hd with ⟨k, hk⟩; omega
  · exfalso; rcases hd with ⟨k, hk⟩; omega
  · exfalso; rcases hd with ⟨k, hk⟩; omega
  · right; rfl

/-- Explicit non-vacuity witness: diagonal 3-tensor `T(u,v,w) = u₀v₀w₀ + u₁v₁w₁` over `𝔽_3`
    satisfies exact `|Z(T)| = 25` (`3^4 = 81 ≤ 3^2 · 25 = 225`, so `r = 2`), giving a concrete
    linear slice-rank bound via `linear_reverse_analytic_to_partition_rank_all_primes`! -/
def diagT3_F3 : Tensor3 3 2 2 2 := fun i j k =>
  if i = j && j = k then ⟨1, by decide⟩ else ⟨0, by decide⟩

theorem nonvacuity_diagT3_F3 :
    zeroSetCard (by decide : 0 < 3) diagT3_F3 = 25 ∧
    3 ^ (2 + 2) ≤ 3 ^ 2 * zeroSetCard (by decide : 0 < 3) diagT3_F3 ∧
    HasSliceRankLe (by decide : 0 < 3) diagT3_F3 26 := by
  have hz : zeroSetCard (by decide : 0 < 3) diagT3_F3 = 25 := by decide +kernel
  have hbias : 3 ^ (2 + 2) ≤ 3 ^ 2 * zeroSetCard (by decide : 0 < 3) diagT3_F3 := by
    rw [hz]; decide
  have hsr := linear_reverse_analytic_to_partition_rank_all_primes isPrime_3 diagT3_F3 hbias
  simp only [show 3 ≤ 3 by decide, ↓reduceIte] at hsr
  exact ⟨hz, hbias, hsr⟩

end LinearFrontier.P1LinearReverseRank
