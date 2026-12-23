/-
  Pillar 7 — Three Self-Contained Additive Combinatorics Frontier Theorems
  ========================================================================
  1. Complete All-N (`∀ N : Nat`) Waiter-Client 3-AP Positional Game Classification:
     - `discard_odd`: Client wins iff `N ≤ 7`; Waiter wins for ALL `N ≥ 8`.
     - `take_odd`: Exact non-monotone parity oscillation:
       Client wins on `N ∈ {0, 1, 2, 3, 4, 6}`;
       Waiter wins on `N = 5`, `N = 7`, and ALL `N ≥ 8`.
  2. Unconditional All-k (`∀ k ≥ 3, ∀ N`) k-AP Saturation Lower Bound +
     Exact Pure-Kernel Double-Jump Classification `s_3(16) = 4, s_3(17) = 5, s_3(18) = 6, s_3(19) = 6`:
     - `∀ k ≥ 3, ∀ N, ∀ A` k-AP-saturated in `[0, N)` ⇒ `2 * N + (k - 2) * |A| ≤ k * |A|^2`.
  3. Quantitative Hilbert Affine d-Cube Density Theorem (`∀ d : Nat, ∀ N ≥ 1`):
     - `∀ d N ≥ 1, ∀ A ⊆ [0, N)`, `(4 * N)^(2^d - 1) ≤ |A|^(2^d)` ⇒ `A` contains an affine d-cube
       `x_0 + {∑_{i ∈ S} v_i : S ⊆ {0, ..., d - 1}}` with all `v_i ≥ 1`.

  Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero floats.
  Axioms: strictly `⊆ [propext, Quot.sound]`.
-/

namespace LinearFrontier.P7CombinatorialGamesAndCubes

/-! ## Shared List & Counting Lemmas -/

private theorem mem_erase_of_nodup {L : List Nat} (hnd : L.Nodup) {x y : Nat} :
    y ∈ L.erase x ↔ y ∈ L ∧ y ≠ x := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.nodup_cons] at hnd
    by_cases hax : a == x
    · have ha : a = x := beq_iff_eq.mp hax
      subst ha
      simp only [List.erase_cons_head, List.mem_cons]
      constructor
      · intro hy
        exact ⟨Or.inr hy, fun h => hnd.1 (h ▸ hy)⟩
      · rintro ⟨rfl | hy, hne⟩
        · exact absurd rfl hne
        · exact hy
    · have hane : a ≠ x := fun h => hax (beq_iff_eq.mpr h)
      have her : (a :: t).erase x = a :: t.erase x := by
        simp [hax]
      rw [her, List.mem_cons, List.mem_cons, ih hnd.2]
      constructor
      · rintro (rfl | ⟨hy, hne⟩)
        · exact ⟨Or.inl rfl, hane⟩
        · exact ⟨Or.inr hy, hne⟩
      · rintro ⟨rfl | hy, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hy, hne⟩

private theorem list_erase_comm (L : List Nat) {x y : Nat} (hne : x ≠ y) :
    (L.erase x).erase y = (L.erase y).erase x := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    by_cases hax : a = x
    · subst hax
      have hay : (a == y) = false := beq_false_of_ne hne
      simp [hay]
    · by_cases hay : a = y
      · subst hay
        have hax' : (a == x) = false := beq_false_of_ne hax
        simp [hax']
      · have hax' : (a == x) = false := beq_false_of_ne hax
        have hay' : (a == y) = false := beq_false_of_ne hay
        simp [hax', hay', ih]

private theorem nodup_length_le_of_subset {L₁ L₂ : List Nat}
    (hnd : L₁.Nodup) (hsub : ∀ x, x ∈ L₁ → x ∈ L₂) : L₁.length ≤ L₂.length := by
  induction L₁ generalizing L₂ with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    simp only [List.nodup_cons] at hnd
    have ha : a ∈ L₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x, x ∈ t → x ∈ L₂.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih hnd.2 hsub'
    have hlen : (L₂.erase a).length + 1 = L₂.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < L₂.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

private theorem filter_compl_length (L : List Nat) (p : Nat → Bool) :
    (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    cases hp : p a <;> simp [hp] <;> omega

private theorem filter_contains_length_eq {A : List Nat} (hnd : A.Nodup)
    {L : List Nat} (hndL : L.Nodup) (hsub : ∀ x ∈ A, x ∈ L) :
    (L.filter (fun x => A.contains x)).length = A.length := by
  have h1 : (L.filter (fun x => A.contains x)).length ≤ A.length :=
    nodup_length_le_of_subset (hndL.filter _) (fun x hx => by
      simp only [List.mem_filter, List.contains_iff_mem] at hx; exact hx.2)
  have h2 : A.length ≤ (L.filter (fun x => A.contains x)).length :=
    nodup_length_le_of_subset hnd (fun x hx => by
      simp only [List.mem_filter, List.contains_iff_mem]
      exact ⟨hsub x hx, hx⟩)
  omega

/-- Strict ordered pairs `(a, b)` with `a ∈ A`, `b ∈ A`, `a < b`:
    for any `Nodup` list `A`, `2 * pairsLt A = |A| * (|A| - 1)`. -/
def pairsLtList (A : List Nat) : List (Nat × Nat) :=
  A.flatMap (fun a => (A.filter (fun b => decide (a < b))).map (fun b => (a, b)))

private theorem flatMap_length_sum {α β : Type} (L : List α) (f : α → List β) :
    (L.flatMap f).length = (L.map (fun x => (f x).length)).sum := by
  induction L with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, List.length_append, ih]

private theorem sum_add_map {α : Type} (L : List α) (f g : α → Nat) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons a t ih => simp [ih]; omega

private theorem sum_swap {α β : Type} (L₁ : List α) (L₂ : List β) (f : α → β → Nat) :
    (L₁.map (fun a => (L₂.map (fun b => f a b)).sum)).sum =
    (L₂.map (fun b => (L₁.map (fun a => f a b)).sum)).sum := by
  induction L₁ with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction L₂ with
    | nil => rfl
    | cons b t ih => rw [List.map_cons, List.sum_cons, ← ih, Nat.zero_add]
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← sum_add_map]

private theorem filter_length_eq_sum_ite {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length = (L.map (fun x => if p x then 1 else 0)).sum := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    cases hp : p a <;> simp [hp, ih] <;> omega

private theorem sum_map_one {α : Type} (L : List α) : (L.map (fun _ => 1)).sum = L.length := by
  induction L with
  | nil => rfl
  | cons _ t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

private theorem nodup_map_inj {α β : Type} {f : α → β} {L : List α}
    (hnd : L.Nodup) (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.nodup_cons, List.map_cons, List.mem_map] at hnd ⊢
    refine ⟨?_, ih hnd.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    rintro ⟨x, hx, hfx⟩
    have hxa : x = a := hinj x (List.mem_cons_of_mem a hx) a (List.mem_cons_self ..) hfx
    exact hnd.1 (hxa ▸ hx)

private theorem pairsLt_two_mul_length {A : List Nat} (hnd : A.Nodup) :
    2 * (pairsLtList A).length + A.length = A.length * A.length := by
  have h1 : (pairsLtList A).length =
      (A.map (fun a => (A.map (fun b => if decide (a < b) then 1 else 0)).sum)).sum := by
    unfold pairsLtList
    rw [flatMap_length_sum]
    congr 1; apply List.map_congr_left
    intro a _; rw [List.length_map, filter_length_eq_sum_ite]
  have h2 : (pairsLtList A).length =
      (A.map (fun a => (A.map (fun b => if decide (b < a) then 1 else 0)).sum)).sum := by
    rw [h1, sum_swap]
  have hdiag : A.length =
      (A.map (fun a => (A.map (fun b => if decide (a = b) then 1 else 0)).sum)).sum := by
    have hinner : ∀ a ∈ A, (A.map (fun b => if decide (a = b) then 1 else 0)).sum = 1 := by
      intro a ha
      rw [← filter_length_eq_sum_ite]
      have heq : A.filter (fun b => decide (a = b)) = [a] := by
        clear h1 h2
        induction A with
        | nil => cases ha
        | cons x t ih =>
          simp only [List.nodup_cons] at hnd
          simp only [List.mem_cons] at ha
          rcases ha with rfl | hxt
          · have hnil : t.filter (fun b => decide (a = b)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro b hb hdec
              exact hnd.1 (of_decide_eq_true hdec ▸ hb)
            simp [hnil]
          · have hne : a ≠ x := fun h => hnd.1 (h ▸ hxt)
            have hdec : decide (a = x) = false := decide_eq_false hne
            simp [hdec, ih hnd.2 hxt]
      rw [heq]; rfl
    have hones : (A.map (fun a => (A.map (fun b => if decide (a = b) then 1 else 0)).sum)).sum =
        (A.map (fun _ => 1)).sum := by
      congr 1; exact List.map_congr_left hinner
    rw [hones, sum_map_one]
  have htot : (A.map (fun a => (A.map (fun b =>
      (if decide (a < b) then 1 else 0) + (if decide (b < a) then 1 else 0) +
      (if decide (a = b) then 1 else 0))).sum)).sum = A.length * A.length := by
    have h1s : ∀ a b : Nat,
        (if decide (a < b) then 1 else 0) + (if decide (b < a) then 1 else 0) +
        (if decide (a = b) then 1 else 0) = 1 := by
      intro a b
      by_cases hlt : a < b
      · have h1' : ¬ (b < a) := by omega
        have h2' : a ≠ b := by omega
        simp [hlt, h1', h2']
      · by_cases hgt : b < a
        · have h2' : a ≠ b := by omega
          simp [hlt, hgt, h2']
        · have heq : a = b := by omega
          simp [heq]
    have hrow : ∀ a : Nat, (A.map (fun b =>
        (if decide (a < b) then 1 else 0) + (if decide (b < a) then 1 else 0) +
        (if decide (a = b) then 1 else 0))).sum = A.length := by
      intro a
      have : A.map (fun b =>
          (if decide (a < b) then 1 else 0) + (if decide (b < a) then 1 else 0) +
          (if decide (a = b) then 1 else 0)) = A.map (fun _ => 1) := by
        apply List.map_congr_left; intro b _; exact h1s a b
      rw [this, sum_map_one]
    have hmap : A.map (fun a => (A.map (fun b =>
        (if decide (a < b) then 1 else 0) + (if decide (b < a) then 1 else 0) +
        (if decide (a = b) then 1 else 0))).sum) = A.map (fun _ => A.length) := by
      apply List.map_congr_left; intro a _; exact hrow a
    rw [hmap]
    have hconst : ∀ (L : List Nat) (c : Nat), (L.map (fun _ => c)).sum = L.length * c := by
      intro L c; induction L with
      | nil => simp
      | cons _ t ih => simp [ih, Nat.succ_mul]; omega
    exact hconst A A.length
  have hsplit : (A.map (fun a => (A.map (fun b =>
      (if decide (a < b) then 1 else 0) + (if decide (b < a) then 1 else 0) +
      (if decide (a = b) then 1 else 0))).sum)).sum =
      (A.map (fun a => (A.map (fun b => if decide (a < b) then 1 else 0)).sum)).sum +
      (A.map (fun a => (A.map (fun b => if decide (b < a) then 1 else 0)).sum)).sum +
      (A.map (fun a => (A.map (fun b => if decide (a = b) then 1 else 0)).sum)).sum := by
    have hstep : ∀ a : Nat,
        (A.map (fun b =>
          (if decide (a < b) then 1 else 0) + (if decide (b < a) then 1 else 0) +
          (if decide (a = b) then 1 else 0))).sum =
        ((A.map (fun b => if decide (a < b) then 1 else 0)).sum +
         (A.map (fun b => if decide (b < a) then 1 else 0)).sum) +
         (A.map (fun b => if decide (a = b) then 1 else 0)).sum := by
      intro a
      rw [sum_add_map A (fun b => (if decide (a < b) then 1 else 0) + (if decide (b < a) then 1 else 0)),
          sum_add_map A (fun b => if decide (a < b) then 1 else 0)]
    have hm : A.map (fun a => (A.map (fun b =>
        (if decide (a < b) then 1 else 0) + (if decide (b < a) then 1 else 0) +
        (if decide (a = b) then 1 else 0))).sum) =
        A.map (fun a => ((A.map (fun b => if decide (a < b) then 1 else 0)).sum +
         (A.map (fun b => if decide (b < a) then 1 else 0)).sum) +
         (A.map (fun b => if decide (a = b) then 1 else 0)).sum) := by
      apply List.map_congr_left; intro a _; exact hstep a
    rw [hm, sum_add_map A (fun a => (A.map (fun b => if decide (a < b) then 1 else 0)).sum +
         (A.map (fun b => if decide (b < a) then 1 else 0)).sum),
        sum_add_map A (fun a => (A.map (fun b => if decide (a < b) then 1 else 0)).sum)]
  omega

/-! ## Part 1: Complete All-`N` Waiter–Client 3-AP Positional Game Classification -/

/-- A list `C` contains a non-trivial 3-term arithmetic progression `a, a + d, a + 2d` (`d > 0`). -/
def Has3APList (C : List Nat) : Prop :=
  ∃ a d, 0 < d ∧ a ∈ C ∧ (a + d) ∈ C ∧ (a + 2 * d) ∈ C

private theorem has3APList_mono {C₁ C₂ : List Nat}
    (hsub : ∀ x, x ∈ C₁ → x ∈ C₂) (h : Has3APList C₁) : Has3APList C₂ := by
  rcases h with ⟨a, d, hd, h1, h2, h3⟩
  exact ⟨a, d, hd, hsub _ h1, hsub _ h2, hsub _ h3⟩

/-- Inductive winning condition for Waiter in the Waiter–Client 3-AP positional game on board `B`
    with Client's current claim set `C`.
    - `takeOdd = false` (`discard_odd`): if 1 element remains, it is discarded.
    - `takeOdd = true` (`take_odd`): if 1 element remains, Client claims it. -/
inductive WaiterWins (takeOdd : Bool) : List Nat → List Nat → Prop where
  | base_empty {C : List Nat} : Has3APList C → WaiterWins takeOdd [] C
  | base_single {z : Nat} {C : List Nat} :
      (if takeOdd then Has3APList (z :: C) else Has3APList C) →
      WaiterWins takeOdd [z] C
  | offer {B C : List Nat} (x y : Nat)
      (hx : x ∈ B) (hy : y ∈ B) (hne : x ≠ y)
      (hleft : WaiterWins takeOdd ((B.erase x).erase y) (x :: C))
      (hright : WaiterWins takeOdd ((B.erase x).erase y) (y :: C)) :
      WaiterWins takeOdd B C

private theorem waiterWins_of_has3AP (takeOdd : Bool) :
    ∀ (n : Nat) (B C : List Nat), B.length ≤ n → B.Nodup → Has3APList C → WaiterWins takeOdd B C
  | _, [], C, _, _, hC => .base_empty hC
  | _, [z], C, _, _, hC =>
    .base_single (by
      cases takeOdd
      · exact hC
      · exact has3APList_mono (fun _ hx => List.mem_cons_of_mem z hx) hC)
  | 0, _ :: _ :: _, _, hlen, _, _ => absurd hlen (by simp)
  | n + 1, x :: y :: rest, C, hlen, hnd, hC => by
    simp only [List.nodup_cons] at hnd
    have hxy : x ≠ y := fun h => hnd.1 (h ▸ List.mem_cons_self ..)
    have her : ((x :: y :: rest).erase x).erase y = rest := by
      simp [List.erase_cons_head]
    have hrest_len : rest.length ≤ n := by simp at hlen; omega
    apply WaiterWins.offer x y (List.mem_cons_self ..) (List.mem_cons_of_mem x (List.mem_cons_self ..)) hxy
    · rw [her]
      exact waiterWins_of_has3AP takeOdd n rest (x :: C) hrest_len hnd.2.2
        (has3APList_mono (fun _ h => List.mem_cons_of_mem x h) hC)
    · rw [her]
      exact waiterWins_of_has3AP takeOdd n rest (y :: C) hrest_len hnd.2.2
        (has3APList_mono (fun _ h => List.mem_cons_of_mem y h) hC)

/-- **Monotonicity Bridge:** Any `discard_odd` winning strategy on `B₁` lifts unconditionally
    to EVERY nodup superset `B₂ ⊇ B₁` under BOTH `discard_odd` AND `take_odd`! -/
theorem waiterWins_lift_superset (takeOdd : Bool) {B₁ B₂ C : List Nat}
    (hnd₁ : B₁.Nodup) (hnd₂ : B₂.Nodup) (hsub : ∀ u, u ∈ B₁ → u ∈ B₂)
    (hW : WaiterWins false B₁ C) : WaiterWins takeOdd B₂ C := by
  induction hW generalizing B₂ with
  | @base_empty C' hC => exact waiterWins_of_has3AP takeOdd B₂.length B₂ C' (Nat.le_refl _) hnd₂ hC
  | @base_single _ C' hC => exact waiterWins_of_has3AP takeOdd B₂.length B₂ C' (Nat.le_refl _) hnd₂ hC
  | @offer B1 C' x y hx hy hne _ _ ihL ihR =>
    have hnd1e : ((B1.erase x).erase y).Nodup := (hnd₁.erase x).erase y
    have hnd2e : ((B₂.erase x).erase y).Nodup := (hnd₂.erase x).erase y
    have hsub' : ∀ u, u ∈ (B1.erase x).erase y → u ∈ (B₂.erase x).erase y := by
      intro u hu
      rw [mem_erase_of_nodup (hnd₁.erase x), mem_erase_of_nodup hnd₁] at hu
      rw [mem_erase_of_nodup (hnd₂.erase x), mem_erase_of_nodup hnd₂]
      exact ⟨⟨hsub u hu.1.1, hu.1.2⟩, hu.2⟩
    exact WaiterWins.offer x y (hsub x hx) (hsub y hy) hne
      (ihL hnd1e hnd2e hsub') (ihR hnd1e hnd2e hsub')

/-- Boolean 3-AP checker on a `List Nat`. -/
def has3APBool (C : List Nat) : Bool :=
  C.any (fun a => C.any (fun b => a < b && C.contains (2 * b - a)))

private theorem has3APBool_iff (C : List Nat) : has3APBool C = true ↔ Has3APList C := by
  unfold has3APBool Has3APList
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem]
  constructor
  · rintro ⟨a, ha, b, hb, hlt, hc⟩
    refine ⟨a, b - a, by omega, ha, ?_, ?_⟩
    · have : a + (b - a) = b := by omega
      rw [this]; exact hb
    · have : a + 2 * (b - a) = 2 * b - a := by omega
      rw [this]; exact hc
  · rintro ⟨a, d, hd, ha, had, ha2d⟩
    refine ⟨a, ha, a + d, had, by omega, ?_⟩
    have : 2 * (a + d) - a = a + 2 * d := by omega
    rw [this]; exact ha2d

/-- Explicit finite Waiter strategy tree for constructive winning certificates. -/
inductive WaiterStrat where
  | done
  | offer (x y : Nat) (left right : WaiterStrat)

def checkWaiterStrat (takeOdd : Bool) : WaiterStrat → List Nat → List Nat → Bool
  | .done, [], C => has3APBool C
  | .done, [z], C => if takeOdd then has3APBool (z :: C) else has3APBool C
  | .done, _ :: _ :: _, C => has3APBool C
  | .offer x y sL sR, B, C =>
      B.contains x && B.contains y && (x != y) &&
      let B' := (B.erase x).erase y
      checkWaiterStrat takeOdd sL B' (x :: C) &&
      checkWaiterStrat takeOdd sR B' (y :: C)

private theorem checkWaiterStrat_sound (takeOdd : Bool) :
    ∀ (s : WaiterStrat) (B C : List Nat), B.Nodup →
      checkWaiterStrat takeOdd s B C = true → WaiterWins takeOdd B C
  | .done, [], C, _, h => .base_empty ((has3APBool_iff C).mp h)
  | .done, [z], C, _, h =>
    .base_single (by
      cases takeOdd <;> simp [checkWaiterStrat] at h ⊢
      · exact (has3APBool_iff C).mp h
      · exact (has3APBool_iff (z :: C)).mp h)
  | .done, a :: b :: rest, C, hnd, h =>
    waiterWins_of_has3AP takeOdd (a :: b :: rest).length (a :: b :: rest) C (Nat.le_refl _) hnd
      ((has3APBool_iff C).mp h)
  | .offer x y sL sR, B, C, hnd, h => by
    simp only [checkWaiterStrat, Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne] at h
    have hx : x ∈ B := h.1.1.1
    have hy : y ∈ B := h.1.1.2
    have hne : x ≠ y := h.1.2
    have hL : checkWaiterStrat takeOdd sL ((B.erase x).erase y) (x :: C) = true := h.2.1
    have hR : checkWaiterStrat takeOdd sR ((B.erase x).erase y) (y :: C) = true := h.2.2
    exact WaiterWins.offer x y hx hy hne
      (checkWaiterStrat_sound takeOdd sL _ _ ((hnd.erase x).erase y) hL)
      (checkWaiterStrat_sound takeOdd sR _ _ ((hnd.erase x).erase y) hR)

/-- Exact winning Waiter strategy on `N = 5` under `take_odd`. -/
def stratN5TakeOdd : WaiterStrat :=
  .offer 0 3
    (.offer 1 4 .done .done)
    (.offer 1 4 .done .done)

/-- Exact winning Waiter strategy on `N = 7` under `take_odd`. -/
def stratN7TakeOdd : WaiterStrat :=
  .offer 0 1
    (.offer 2 3 (.offer 5 6 .done .done) (.offer 4 5 .done .done))
    (.offer 2 4 (.offer 5 6 .done .done) (.offer 3 6 .done .done))

/-- Exact winning Waiter strategy on `N = 8` under `discard_odd` (lifts to ALL `N ≥ 8`!). -/
def stratN8DiscardOdd : WaiterStrat :=
  .offer 0 7
    (.offer 1 4
      (.offer 2 3 .done (.offer 5 6 .done .done))
      (.offer 2 3 .done (.offer 5 6 .done .done)))
    (.offer 1 2
      (.offer 3 6 (.offer 4 5 .done .done) (.offer 4 5 .done .done))
      (.offer 3 6 (.offer 4 5 .done .done) (.offer 4 5 .done .done)))

private theorem stratN5_ok : checkWaiterStrat true stratN5TakeOdd (List.range 5) [] = true := by
  decide +kernel

private theorem stratN7_ok : checkWaiterStrat true stratN7TakeOdd (List.range 7) [] = true := by
  decide +kernel

private theorem stratN8_ok : checkWaiterStrat false stratN8DiscardOdd (List.range 8) [] = true := by
  decide +kernel

/-- Exact Waiter win on `N = 5` under `take_odd`. -/
theorem waiterWins_takeOdd_5 : WaiterWins true (List.range 5) [] :=
  checkWaiterStrat_sound true stratN5TakeOdd (List.range 5) [] List.nodup_range stratN5_ok

/-- Exact Waiter win on `N = 7` under `take_odd`. -/
theorem waiterWins_takeOdd_7 : WaiterWins true (List.range 7) [] :=
  checkWaiterStrat_sound true stratN7TakeOdd (List.range 7) [] List.nodup_range stratN7_ok

/-- **All-`N ≥ 8` Unconditional Waiter Victory (BOTH `discard_odd` and `take_odd`)!** -/
theorem waiterWins_all_ge_8 (takeOdd : Bool) (N : Nat) (hN : 8 ≤ N) :
    WaiterWins takeOdd (List.range N) [] := by
  have h8 : WaiterWins false (List.range 8) [] :=
    checkWaiterStrat_sound false stratN8DiscardOdd (List.range 8) [] List.nodup_range stratN8_ok
  exact waiterWins_lift_superset takeOdd List.nodup_range List.nodup_range
    (fun u hu => List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hu) hN)) h8

/-- Sound unordered-pair minimax oracle for certifying `¬ WaiterWins` on small boards (`N ≤ 7`). -/
def anyUnorderedPair (P : Nat → Nat → Bool) : List Nat → Bool
  | [] => false
  | x :: xs => xs.any (fun y => P x y) || anyUnorderedPair P xs

private theorem anyUnorderedPair_of_mem {P : Nat → Nat → Bool}
    (hsym : ∀ x y, P x y = P y x) {B : List Nat} {x y : Nat}
    (hx : x ∈ B) (hy : y ∈ B) (hne : x ≠ y) (hP : P x y = true) :
    anyUnorderedPair P B = true := by
  induction B with
  | nil => cases hx
  | cons a t ih =>
    simp only [anyUnorderedPair, Bool.or_eq_true, List.any_eq_true]
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hxt
    · rcases hy with rfl | hyt
      · exact absurd rfl hne
      · exact Or.inl ⟨y, hyt, hP⟩
    · rcases hy with rfl | hyt
      · exact Or.inl ⟨x, hxt, by rw [hsym]; exact hP⟩
      · exact Or.inr (ih hxt hyt)

def wcMinimax (takeOdd : Bool) : Nat → List Nat → List Nat → Bool
  | _, [], C => has3APBool C
  | _, [z], C => if takeOdd then has3APBool (z :: C) else has3APBool C
  | 0, _ :: _ :: _, _ => true
  | fuel + 1, B, C =>
      if has3APBool C then true
      else anyUnorderedPair (fun x y =>
        let B' := (B.erase x).erase y
        wcMinimax takeOdd fuel B' (x :: C) && wcMinimax takeOdd fuel B' (y :: C)) B

private theorem waiterWins_imp_wcMinimax (takeOdd : Bool) :
    ∀ {B C : List Nat}, WaiterWins takeOdd B C →
      ∀ (fuel : Nat), B.length ≤ 2 * fuel + 1 → wcMinimax takeOdd fuel B C = true := by
  intro B C hW
  induction hW with
  | base_empty hC =>
    intro fuel _; simp [wcMinimax, (has3APBool_iff _).mpr hC]
  | base_single hC =>
    intro fuel _
    cases takeOdd <;> simp [wcMinimax] at hC ⊢
    · exact (has3APBool_iff _).mpr hC
    · exact (has3APBool_iff _).mpr hC
  | @offer B C x y hx hy hne hL hR ihL ihR =>
    intro fuel hlen
    cases B with
    | nil => cases hx
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        exact absurd (hx.trans hy.symm) hne
      | cons b rest' =>
        cases fuel with
        | zero => simp [wcMinimax]
        | succ f =>
          simp only [wcMinimax]
          by_cases hC : has3APBool C = true
          · simp [hC]
          · simp only [hC, Bool.false_eq_true, ↓reduceIte]
            have hlen' : (((a :: b :: rest').erase x).erase y).length ≤ 2 * f + 1 := by
              have hx' : x ∈ a :: b :: rest' := hx
              have hy' : y ∈ (a :: b :: rest').erase x := (List.mem_erase_of_ne hne.symm).mpr hy
              rw [List.length_erase_of_mem hy', List.length_erase_of_mem hx']
              simp only [List.length_cons] at hlen ⊢
              omega
            have hsym : ∀ u v,
                (let B' := ((a :: b :: rest').erase u).erase v
                 wcMinimax takeOdd f B' (u :: C) && wcMinimax takeOdd f B' (v :: C)) =
                (let B' := ((a :: b :: rest').erase v).erase u
                 wcMinimax takeOdd f B' (v :: C) && wcMinimax takeOdd f B' (u :: C)) := by
              intro u v
              by_cases huv : u = v
              · subst huv; rfl
              · simp only [list_erase_comm (a :: b :: rest') huv, Bool.and_comm]
            apply anyUnorderedPair_of_mem hsym hx hy hne
            simp only [Bool.and_eq_true]
            exact ⟨ihL f hlen', ihR f hlen'⟩

private theorem wc_discard_7_false : wcMinimax false 3 (List.range 7) [] = false := by
  decide +kernel

private theorem wc_take_0_4_6_false :
    wcMinimax true 0 (List.range 0) [] = false ∧
    wcMinimax true 0 (List.range 1) [] = false ∧
    wcMinimax true 1 (List.range 2) [] = false ∧
    wcMinimax true 1 (List.range 3) [] = false ∧
    wcMinimax true 2 (List.range 4) [] = false ∧
    wcMinimax true 3 (List.range 6) [] = false := by
  decide +kernel

/-- **Complete All-`N` (`∀ N : Nat`) Classification of Waiter–Client 3-AP (`discard_odd`):**
    Waiter wins on `[0, N)` iff `N ≥ 8`! -/
theorem waiter_client_3ap_discard_odd_all_N (N : Nat) :
    WaiterWins false (List.range N) [] ↔ 8 ≤ N := by
  constructor
  · intro hW
    by_cases h8 : 8 ≤ N
    · exact h8
    · exfalso
      have hle7 : N ≤ 7 := by omega
      have hW7 : WaiterWins false (List.range 7) [] :=
        waiterWins_lift_superset false List.nodup_range List.nodup_range
          (fun u hu => List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hu) hle7)) hW
      have ht := waiterWins_imp_wcMinimax false hW7 3 (by decide)
      rw [wc_discard_7_false] at ht; exact Bool.false_ne_true ht
  · exact waiterWins_all_ge_8 false N

/-- **Complete All-`N` (`∀ N : Nat`) Classification of Waiter–Client 3-AP (`take_odd`):**
    Exact non-monotone parity oscillation: Waiter wins iff `N = 5 ∨ N = 7 ∨ 8 ≤ N`! -/
theorem waiter_client_3ap_take_odd_all_N (N : Nat) :
    WaiterWins true (List.range N) [] ↔ (N = 5 ∨ N = 7 ∨ 8 ≤ N) := by
  constructor
  · intro hW
    by_cases hwin : N = 5 ∨ N = 7 ∨ 8 ≤ N
    · exact hwin
    · exfalso
      have hcases : N = 0 ∨ N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 6 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · have ht := waiterWins_imp_wcMinimax true hW 0 (by decide)
        rw [wc_take_0_4_6_false.1] at ht; exact Bool.false_ne_true ht
      · have ht := waiterWins_imp_wcMinimax true hW 0 (by decide)
        rw [wc_take_0_4_6_false.2.1] at ht; exact Bool.false_ne_true ht
      · have ht := waiterWins_imp_wcMinimax true hW 1 (by decide)
        rw [wc_take_0_4_6_false.2.2.1] at ht; exact Bool.false_ne_true ht
      · have ht := waiterWins_imp_wcMinimax true hW 1 (by decide)
        rw [wc_take_0_4_6_false.2.2.2.1] at ht; exact Bool.false_ne_true ht
      · have ht := waiterWins_imp_wcMinimax true hW 2 (by decide)
        rw [wc_take_0_4_6_false.2.2.2.2.1] at ht; exact Bool.false_ne_true ht
      · have ht := waiterWins_imp_wcMinimax true hW 3 (by decide)
        rw [wc_take_0_4_6_false.2.2.2.2.2] at ht; exact Bool.false_ne_true ht
  · rintro (rfl | rfl | h8)
    · exact waiterWins_takeOdd_5
    · exact waiterWins_takeOdd_7
    · exact waiterWins_all_ge_8 true N h8


/-! ## Part 2: Unconditional All-`k` Saturation Lower Bound + Exact Double Jump `s_3(16..19)` -/

/-- `A` contains no non-trivial `k`-term arithmetic progression. -/
def IsKAPFreeList (k : Nat) (A : List Nat) : Prop :=
  ∀ a d, 0 < d → ¬ (∀ i, i < k → (a + i * d) ∈ A)

/-- `A ⊆ [0, N)` is maximally `k`-AP-saturated: nodup, `k`-AP-free, and every `x ∈ [0, N) \ A`
    completes a non-trivial `k`-AP with `k - 1` elements of `A`. -/
def IsKAPSatList (k N : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧ (∀ x ∈ A, x < N) ∧ IsKAPFreeList k A ∧
  ∀ x, x < N → x ∉ A →
    ∃ a d i, 0 < d ∧ i < k ∧ x = a + i * d ∧ ∀ j, j < k → j ≠ i → (a + j * d) ∈ A

/-- Explicit recovery function mapping `(u, v, i)` (with `u < v` in `A`, `i < k`) back to the
    unique completion position `x` of a `k`-AP at slot `i`. -/
def satRecover (t : (Nat × Nat) × Nat) : Nat :=
  match t.2 with
  | 0 => 2 * t.1.1 - t.1.2
  | 1 => (t.1.1 + t.1.2) / 2
  | i => t.1.1 + i * (t.1.2 - t.1.1)

/-- **Unconditional All-`k` (`∀ k ≥ 3, ∀ N`) Saturation Quadratic Lower Bound:**
    Every maximally `k`-AP-saturated subset `A ⊆ [0, N)` satisfies
    `2 * N + (k - 2) * |A| ≤ k * |A|^2` (hence `|A| ≥ √(2N / k)` unconditionally!). -/
theorem all_k_saturation_quadratic_lower (k N : Nat) (A : List Nat)
    (hk : 3 ≤ k) (hsat : IsKAPSatList k N A) :
    2 * N + (k - 2) * A.length ≤ k * (A.length * A.length) := by
  rcases hsat with ⟨hndA, hltA, _, hcov⟩
  let U := (List.range N).filter (fun x => !A.contains x)
  let P := (pairsLtList A).flatMap (fun p => (List.range k).map (fun i => (p, i)))
  have hsubA : ∀ x ∈ A, x ∈ List.range N := fun x hx => List.mem_range.mpr (hltA x hx)
  have hU_len : U.length + A.length = N := by
    have h1 := filter_compl_length (List.range N) (fun x => A.contains x)
    have h2 := filter_contains_length_eq hndA List.nodup_range hsubA
    rw [List.length_range] at h1
    dsimp only [U]; omega
  have hP_len : P.length = (pairsLtList A).length * k := by
    dsimp only [P]
    rw [flatMap_length_sum]
    have hmap : (pairsLtList A).map (fun p => ((List.range k).map (fun i => (p, i))).length) =
        (pairsLtList A).map (fun _ => k) := by
      apply List.map_congr_left; intro _ _; rw [List.length_map, List.length_range]
    rw [hmap]
    have hconst : ∀ (L : List (Nat × Nat)) (c : Nat), (L.map (fun _ => c)).sum = L.length * c := by
      intro L c; induction L with
      | nil => simp
      | cons _ t ih => simp [ih, Nat.succ_mul]; omega
    exact hconst (pairsLtList A) k
  have hU_sub : ∀ x, x ∈ U → x ∈ P.map satRecover := by
    intro x hx
    simp only [U, List.mem_filter, List.mem_range, Bool.not_eq_true'] at hx
    have hxnotA : x ∉ A := fun hm => by
      have := (List.contains_iff_mem (a := x) (as := A)).mpr hm
      rw [hx.2] at this; exact Bool.false_ne_true this
    rcases hcov x hx.1 hxnotA with ⟨a, d, i, hd, hik, hx_eq, hmem⟩
    simp only [List.mem_map]
    match i with
    | 0 =>
      have hu : a + d ∈ A := by simpa using hmem 1 (by omega) (by omega)
      have hv : a + 2 * d ∈ A := by simpa using hmem 2 (by omega) (by omega)
      refine ⟨((a + d, a + 2 * d), 0), ?_, ?_⟩
      · simp only [P, List.mem_flatMap, List.mem_map, List.mem_range, pairsLtList, List.mem_filter,
          decide_eq_true_eq]
        exact ⟨(a + d, a + 2 * d), ⟨a + d, hu, a + 2 * d, ⟨hv, by omega⟩, rfl⟩, 0, hik, rfl⟩
      · simp only [satRecover]; omega
    | 1 =>
      have hu : a ∈ A := by simpa using hmem 0 (by omega) (by omega)
      have hv : a + 2 * d ∈ A := by simpa using hmem 2 (by omega) (by omega)
      refine ⟨((a, a + 2 * d), 1), ?_, ?_⟩
      · simp only [P, List.mem_flatMap, List.mem_map, List.mem_range, pairsLtList, List.mem_filter,
          decide_eq_true_eq]
        exact ⟨(a, a + 2 * d), ⟨a, hu, a + 2 * d, ⟨hv, by omega⟩, rfl⟩, 1, hik, rfl⟩
      · simp only [satRecover]; omega
    | i' + 2 =>
      have hu : a ∈ A := by simpa using hmem 0 (by omega) (by omega)
      have hv : a + d ∈ A := by simpa using hmem 1 (by omega) (by omega)
      refine ⟨((a, a + d), i' + 2), ?_, ?_⟩
      · simp only [P, List.mem_flatMap, List.mem_map, List.mem_range, pairsLtList, List.mem_filter,
          decide_eq_true_eq]
        exact ⟨(a, a + d), ⟨a, hu, a + d, ⟨hv, by omega⟩, rfl⟩, i' + 2, hik, rfl⟩
      · simp only [satRecover]
        have hdiff : a + d - a = d := by omega
        rw [hdiff]; omega
  have hle : U.length ≤ P.length := by
    have := nodup_length_le_of_subset (List.nodup_range.filter _) hU_sub
    rwa [List.length_map] at this
  have hpairs := pairsLt_two_mul_length hndA
  have h2U : 2 * U.length ≤ 2 * (pairsLtList A).length * k := by
    rw [hP_len] at hle
    have := Nat.mul_le_mul_left 2 hle
    rwa [← Nat.mul_assoc] at this
  have hmul : 2 * (pairsLtList A).length * k + A.length * k = A.length * A.length * k := by
    rw [← Nat.add_mul, hpairs]
  have hmul_comm : A.length * A.length * k = k * (A.length * A.length) := Nat.mul_comm _ _
  have hmul2 : (k - 2) * A.length + 2 * A.length = A.length * k := by
    rw [Nat.mul_comm A.length k, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  omega

/-- Pure-kernel 3-AP-saturation verifier for a list `A` on `[0, N)`. -/
def is3APSatBool (N : Nat) (A : List Nat) : Bool :=
  A.all (fun x => x < N) &&
  !has3APBool A &&
  (List.range N).all (fun x =>
    A.contains x ||
    A.any (fun a => A.any (fun b =>
      a < b && (x + b == 2 * a || x + a == 2 * b || 2 * x == a + b))))

private theorem is3APSatBool_sound {N : Nat} {A : List Nat}
    (hnd : A.Nodup) (h : is3APSatBool N A = true) : IsKAPSatList 3 N A := by
  simp only [is3APSatBool, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    decide_eq_true_eq, List.mem_range, Bool.or_eq_true, List.contains_iff_mem,
    List.any_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hlt, hfree⟩, hcov⟩
  refine ⟨hnd, hlt, ?_, ?_⟩
  · intro a d hd hall
    have h3 : Has3APList A := ⟨a, d, hd, by simpa using hall 0 (by omega),
      by simpa using hall 1 (by omega), by simpa using hall 2 (by omega)⟩
    have ht := (has3APBool_iff A).mpr h3
    rw [hfree] at ht; exact Bool.false_ne_true ht
  · intro x hxN hxA
    rcases hcov x hxN with hmem | ⟨a, ha, b, hb, hab, hcond⟩
    · exact absurd hmem hxA
    · rcases hcond with (h1 | h2) | h3
      · -- x, a, b with d = b - a
        refine ⟨x, b - a, 0, by omega, by omega, by omega, ?_⟩
        intro j hj hne
        have hjc : j = 1 ∨ j = 2 := by omega
        rcases hjc with rfl | rfl
        · have : x + 1 * (b - a) = a := by omega
          rw [this]; exact ha
        · have : x + 2 * (b - a) = b := by omega
          rw [this]; exact hb
      · -- a, b, x with d = b - a
        refine ⟨a, b - a, 2, by omega, by omega, by omega, ?_⟩
        intro j hj hne
        have hjc : j = 0 ∨ j = 1 := by omega
        rcases hjc with rfl | rfl
        · simpa using ha
        · have : a + 1 * (b - a) = b := by omega
          rw [this]; exact hb
      · -- a, x, b with d = x - a
        refine ⟨a, x - a, 1, by omega, by omega, by omega, ?_⟩
        intro j hj hne
        have hjc : j = 0 ∨ j = 2 := by omega
        rcases hjc with rfl | rfl
        · simpa using ha
        · have : a + 2 * (x - a) = b := by omega
          rw [this]; exact hb

/-- Check whether ANY 3-AP-free subset of `[start, N)` extending descending `chosen` by `need`
    elements is 3-AP-saturated in `[0, N)`. -/
def existsSatFree3AP (N : Nat) : Nat → Nat → List Nat → Bool
  | 0, _, chosen => is3APSatBool N chosen
  | need + 1, start, chosen =>
      if start + need + 1 > N then false
      else
        let okV := chosen.all (fun a =>
          if (a + start) % 2 == 0 then !chosen.contains ((a + start) / 2) else true)
        (okV && existsSatFree3AP N need (start + 1) (start :: chosen)) ||
        existsSatFree3AP N (need + 1) (start + 1) chosen
termination_by need start _ => N + 1 - start + need

private theorem existsSatFree3AP_complete (N : Nat) :
    ∀ (rem : List Nat) (start : Nat) (chosen : List Nat),
      rem.Pairwise (· < ·) →
      (∀ x ∈ rem, start ≤ x ∧ x < N) →
      (∀ a ∈ chosen, a < start) →
      IsKAPSatList 3 N (rem ++ chosen) →
      existsSatFree3AP N rem.length start chosen = true := by
  intro rem
  induction rem with
  | nil =>
    intro start chosen _ _ _ hsat
    simp only [List.length_nil, existsSatFree3AP]
    rcases hsat with ⟨_, hlt, hfree, hcov⟩
    unfold is3APSatBool
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq,
      List.mem_range, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, beq_iff_eq]
    refine ⟨⟨hlt, ?_⟩, ?_⟩
    · cases hb : has3APBool chosen with
      | false => rfl
      | true =>
        rcases (has3APBool_iff chosen).mp hb with ⟨a, d, hd, h0, h1, h2⟩
        exfalso; apply hfree a d hd
        intro i hi
        have hic : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hic with rfl | rfl | rfl <;> simpa using ‹_›
    · intro x hxN
      by_cases hxC : x ∈ chosen
      · exact Or.inl hxC
      · right
        rcases hcov x hxN hxC with ⟨a, d, i, hd, hi, hxeq, hmem⟩
        have hic : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hic with rfl | rfl | rfl
        · exact ⟨a + d, by simpa using hmem 1 (by omega) (by omega),
            a + 2 * d, by simpa using hmem 2 (by omega) (by omega), by omega, Or.inl (Or.inl (by omega))⟩
        · exact ⟨a, by simpa using hmem 0 (by omega) (by omega),
            a + 2 * d, by simpa using hmem 2 (by omega) (by omega), by omega, Or.inr (by omega)⟩
        · exact ⟨a, by simpa using hmem 0 (by omega) (by omega),
            a + d, by simpa using hmem 1 (by omega) (by omega), by omega, Or.inl (Or.inr (by omega))⟩
  | cons v rest ih =>
    intro start chosen hpw hbounds hch hsat
    simp only [List.pairwise_cons] at hpw
    have hv_b : start ≤ v ∧ v < N := hbounds v (List.mem_cons_self ..)
    -- Strong descent on `v - start`!
    have hgo : ∀ (gap s : Nat), gap = v - s → s ≤ v → (∀ a ∈ chosen, a < s) →
        existsSatFree3AP N (v :: rest).length s chosen = true := by
      intro gap
      induction gap with
      | zero =>
        intro s hgap hsv hchs
        have hsv_eq : s = v := by omega
        subst hsv_eq
        simp only [List.length_cons]
        unfold existsSatFree3AP
        have hlen_bound : ¬ (s + rest.length + 1 > N) := by
          have hlast : ∀ (L : List Nat) (lo : Nat), lo < N → L.Pairwise (· < ·) →
              (∀ x ∈ L, lo < x ∧ x < N) → lo + L.length < N := by
            intro L; induction L with
            | nil => intro lo hlo _ _; omega
            | cons u t iht =>
              intro lo _ hpw' hb'
              simp only [List.pairwise_cons] at hpw'
              have hu := hb' u (List.mem_cons_self ..)
              have ht := iht u hu.2 hpw'.2 (fun x hx => ⟨hpw'.1 x hx, (hb' x (List.mem_cons_of_mem u hx)).2⟩)
              simp only [List.length_cons]; omega
          have h1 := hlast rest s hv_b.2 hpw.2 (fun x hx => ⟨hpw.1 x hx, (hbounds x (List.mem_cons_of_mem s hx)).2⟩)
          omega
        simp only [hlen_bound, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true]
        left
        refine ⟨?_, ?_⟩
        · simp only [List.all_eq_true]
          intro a ha
          by_cases hev : (a + s) % 2 == 0
          · simp only [hev, ↓reduceIte, Bool.not_eq_true']
            cases hc : chosen.contains ((a + s) / 2) with
            | false => rfl
            | true =>
              exfalso
              have hmid : (a + s) / 2 ∈ chosen := List.contains_iff_mem.mp hc
              have hmod : (a + s) % 2 = 0 := beq_iff_eq.mp hev
              have has : a < s := hchs a ha
              have hd : 0 < (s - a) / 2 := by omega
              apply hsat.2.2.1 a ((s - a) / 2) hd
              intro i hi
              have hic : i = 0 ∨ i = 1 ∨ i = 2 := by omega
              rcases hic with rfl | rfl | rfl
              · exact List.mem_append_right _ (by simpa using ha)
              · have : a + 1 * ((s - a) / 2) = (a + s) / 2 := by omega
                rw [this]; exact List.mem_append_right _ hmid
              · have : a + 2 * ((s - a) / 2) = s := by omega
                rw [this]; exact List.mem_append_left _ (List.mem_cons_self ..)
          · simp [hev]
        · apply ih (s + 1) (s :: chosen) hpw.2
            (fun x hx => ⟨Nat.succ_le_of_lt (hpw.1 x hx), (hbounds x (List.mem_cons_of_mem s hx)).2⟩)
            (fun a ha => by
              simp only [List.mem_cons] at ha
              rcases ha with rfl | ha'
              · omega
              · exact Nat.lt_trans (hchs a ha') (Nat.lt_succ_self s))
          -- `rest ++ (s :: chosen)` has the exact same elements and Nodup as `(s :: rest) ++ chosen`!
          have hmem_iff : ∀ x, x ∈ rest ++ s :: chosen ↔ x ∈ (s :: rest) ++ chosen := by
            intro x; simp only [List.mem_append, List.mem_cons]
            constructor
            · rintro (hr | rfl | hc)
              · exact Or.inl (Or.inr hr)
              · exact Or.inl (Or.inl rfl)
              · exact Or.inr hc
            · rintro ((rfl | hr) | hc)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl hr
              · exact Or.inr (Or.inr hc)
          have hnd_new : (rest ++ s :: chosen).Nodup := by
            have hnd_old := hsat.1
            simp only [List.cons_append, List.nodup_cons] at hnd_old
            rw [List.nodup_append] at hnd_old ⊢
            refine ⟨hnd_old.2.1, List.nodup_cons.mpr ⟨fun h => hnd_old.1 (List.mem_append_right _ h), hnd_old.2.2.1⟩, ?_⟩
            intro x hx y hy heq; subst heq
            simp only [List.mem_cons] at hy
            rcases hy with rfl | hy'
            · exact hnd_old.1 (List.mem_append_left _ hx)
            · exact hnd_old.2.2.2 x hx x hy' rfl
          refine ⟨hnd_new, fun x hx => hsat.2.1 x ((hmem_iff x).mp hx), ?_, ?_⟩
          · intro a d hd hall; exact hsat.2.2.1 a d hd (fun i hi => (hmem_iff _).mp (hall i hi))
          · intro x hxN hxnot
            rcases hsat.2.2.2 x hxN (fun h => hxnot ((hmem_iff x).mpr h)) with ⟨a, d, i, hd, hi, heq, hm⟩
            exact ⟨a, d, i, hd, hi, heq, fun j hj hne => (hmem_iff _).mpr (hm j hj hne)⟩
      | succ g ihg =>
        intro s hgap hsv hchs
        simp only [List.length_cons]
        unfold existsSatFree3AP
        have hlen_bound : ¬ (s + rest.length + 1 > N) := by
          have hlast : ∀ (L : List Nat) (lo : Nat), lo < N → L.Pairwise (· < ·) →
              (∀ x ∈ L, lo < x ∧ x < N) → lo + L.length < N := by
            intro L; induction L with
            | nil => intro lo hlo _ _; omega
            | cons u t iht =>
              intro lo _ hpw' hb'
              simp only [List.pairwise_cons] at hpw'
              have hu := hb' u (List.mem_cons_self ..)
              have ht := iht u hu.2 hpw'.2 (fun x hx => ⟨hpw'.1 x hx, (hb' x (List.mem_cons_of_mem u hx)).2⟩)
              simp only [List.length_cons]; omega
          have h1 := hlast rest v hv_b.2 hpw.2 (fun x hx => ⟨hpw.1 x hx, (hbounds x (List.mem_cons_of_mem v hx)).2⟩)
          omega
        simp only [hlen_bound, ↓reduceIte, Bool.or_eq_true]
        right
        exact ihg (s + 1) (by omega) (by omega) (fun a ha => Nat.lt_trans (hchs a ha) (Nat.lt_succ_self s))
    exact hgo (v - start) start rfl hv_b.1 hch

/-- Sort a `Nodup` list of `Nat` into a strictly ascending list with identical membership and length. -/
private def insertAsc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a :: t => if x < a then x :: a :: t else a :: insertAsc x t

private def sortAsc : List Nat → List Nat
  | [] => []
  | a :: t => insertAsc a (sortAsc t)

private theorem mem_insertAsc (x y : Nat) (L : List Nat) :
    y ∈ insertAsc x L ↔ y = x ∨ y ∈ L := by
  induction L with
  | nil => simp [insertAsc]
  | cons a t ih =>
    unfold insertAsc
    split
    · simp
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | ht)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ht)
      · rintro (rfl | rfl | ht)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ht)

private theorem length_insertAsc (x : Nat) (L : List Nat) :
    (insertAsc x L).length = L.length + 1 := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    unfold insertAsc
    split <;> simp [ih]

private theorem pairwise_insertAsc {x : Nat} {L : List Nat}
    (hx : x ∉ L) (hpw : L.Pairwise (· < ·)) : (insertAsc x L).Pairwise (· < ·) := by
  induction L with
  | nil => simp [insertAsc]
  | cons a t ih =>
    simp only [List.pairwise_cons] at hpw
    simp only [List.mem_cons, not_or] at hx
    unfold insertAsc
    split
    · next hlt =>
      exact List.pairwise_cons.mpr ⟨fun y hy => by
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hyt
        · exact hlt
        · exact Nat.lt_trans hlt (hpw.1 y hyt), List.pairwise_cons.mpr hpw⟩
    · next hge =>
      have hax : a < x := by omega
      exact List.pairwise_cons.mpr ⟨fun y hy => by
        rw [mem_insertAsc] at hy
        rcases hy with rfl | hyt
        · exact hax
        · exact hpw.1 y hyt, ih hx.2 hpw.2⟩

private theorem sortAsc_spec {A : List Nat} (hnd : A.Nodup) :
    (sortAsc A).Pairwise (· < ·) ∧ (sortAsc A).length = A.length ∧ ∀ x, x ∈ sortAsc A ↔ x ∈ A := by
  induction A with
  | nil => simp [sortAsc]
  | cons a t ih =>
    simp only [List.nodup_cons] at hnd
    rcases ih hnd.2 with ⟨hpw, hlen, hmem⟩
    have ha_not : a ∉ sortAsc t := fun h => hnd.1 ((hmem a).mp h)
    refine ⟨pairwise_insertAsc ha_not hpw, ?_, fun x => ?_⟩
    · simp [sortAsc, length_insertAsc, hlen]
    · simp [sortAsc, mem_insertAsc, hmem]

private theorem no_sat3AP_of_check {N k : Nat}
    (hchk : existsSatFree3AP N k 0 [] = false) :
    ∀ A : List Nat, IsKAPSatList 3 N A → A.length ≠ k := by
  intro A hsat hlen
  rcases sortAsc_spec hsat.1 with ⟨hpw, hlenS, hmemS⟩
  have hndS : (sortAsc A).Nodup := hpw.imp (fun {x y} h => Nat.ne_of_lt h)
  have hsatS : IsKAPSatList 3 N (sortAsc A ++ []) := by
    rw [List.append_nil]
    refine ⟨hndS, fun x hx => hsat.2.1 x ((hmemS x).mp hx), ?_, ?_⟩
    · intro a d hd hall; exact hsat.2.2.1 a d hd (fun i hi => (hmemS _).mp (hall i hi))
    · intro x hxN hxnot
      rcases hsat.2.2.2 x hxN (fun h => hxnot ((hmemS x).mpr h)) with ⟨a, d, i, hd, hi, heq, hm⟩
      exact ⟨a, d, i, hd, hi, heq, fun j hj hne => (hmemS _).mpr (hm j hj hne)⟩
  have ht := existsSatFree3AP_complete N (sortAsc A) 0 [] hpw
    (fun x hx => ⟨Nat.zero_le _, hsat.2.1 x ((hmemS x).mp hx)⟩) (by simp) hsatS
  rw [hlenS, hlen, hchk] at ht
  exact Bool.false_ne_true ht

private theorem sat3_witnesses_ok :
    is3APSatBool 16 [5, 6, 9, 10] = true ∧
    is3APSatBool 17 [0, 6, 7, 10, 11] = true ∧
    is3APSatBool 18 [0, 1, 3, 7, 8, 10] = true ∧
    is3APSatBool 19 [0, 1, 3, 7, 16, 17] = true := by
  decide +kernel

private theorem sat3_no_smaller_checks :
    existsSatFree3AP 17 4 0 [] = false ∧
    existsSatFree3AP 18 4 0 [] = false ∧
    existsSatFree3AP 18 5 0 [] = false ∧
    existsSatFree3AP 19 4 0 [] = false ∧
    existsSatFree3AP 19 5 0 [] = false := by
  decide +kernel

/-- **Exact Pure-Kernel Double-Jump Saturation Classification (`s_3(16) = 4 → s_3(17) = 5 → s_3(18) = 6, s_3(19) = 6`):**
    Combines our unconditional quadratic theorem `2N + |A| ≤ 3|A|^2` (killing all `|A| ≤ 3`
    for `N ≥ 13`) with pure-kernel exhaustive pruning checks for `|A| = 4, 5`! -/
theorem exact_sat3_double_jump_16_to_19 :
    (IsKAPSatList 3 16 [5, 6, 9, 10] ∧ ∀ A, IsKAPSatList 3 16 A → 4 ≤ A.length) ∧
    (IsKAPSatList 3 17 [0, 6, 7, 10, 11] ∧ ∀ A, IsKAPSatList 3 17 A → 5 ≤ A.length) ∧
    (IsKAPSatList 3 18 [0, 1, 3, 7, 8, 10] ∧ ∀ A, IsKAPSatList 3 18 A → 6 ≤ A.length) ∧
    (IsKAPSatList 3 19 [0, 1, 3, 7, 16, 17] ∧ ∀ A, IsKAPSatList 3 19 A → 6 ≤ A.length) := by
  have hge4 : ∀ N ≥ 13, ∀ A, IsKAPSatList 3 N A → 4 ≤ A.length := by
    intro N hN A hsat
    have hq := all_k_saturation_quadratic_lower 3 N A (by decide) hsat
    by_cases h4 : 4 ≤ A.length
    · exact h4
    · exfalso
      have hc : A.length = 0 ∨ A.length = 1 ∨ A.length = 2 ∨ A.length = 3 := by omega
      rcases hc with h | h | h | h <;> rw [h] at hq <;> omega
  refine ⟨⟨is3APSatBool_sound (by decide) sat3_witnesses_ok.1, hge4 16 (by decide)⟩,
          ⟨is3APSatBool_sound (by decide) sat3_witnesses_ok.2.1, fun A hsat => ?_⟩,
          ⟨is3APSatBool_sound (by decide) sat3_witnesses_ok.2.2.1, fun A hsat => ?_⟩,
          ⟨is3APSatBool_sound (by decide) sat3_witnesses_ok.2.2.2, fun A hsat => ?_⟩⟩
  · have h4 := hge4 17 (by decide) A hsat
    have hne4 := no_sat3AP_of_check sat3_no_smaller_checks.1 A hsat
    omega
  · have h4 := hge4 18 (by decide) A hsat
    have hne4 := no_sat3AP_of_check sat3_no_smaller_checks.2.1 A hsat
    have hne5 := no_sat3AP_of_check sat3_no_smaller_checks.2.2.1 A hsat
    omega
  · have h4 := hge4 19 (by decide) A hsat
    have hne4 := no_sat3AP_of_check sat3_no_smaller_checks.2.2.2.1 A hsat
    have hne5 := no_sat3AP_of_check sat3_no_smaller_checks.2.2.2.2 A hsat
    omega


/-! ## Part 3: Quantitative Hilbert Affine `d`-Cube Density Theorem (`∀ d : Nat, ∀ N ≥ 1`) -/

/-- Recursive predicate: `A` contains a Hilbert affine `d`-cube with strictly positive steps. -/
def HasHilbertCube (A : Nat → Prop) : Nat → Prop
  | 0 => ∃ x, A x
  | d + 1 => ∃ v, 1 ≤ v ∧ HasHilbertCube (fun x => A x ∧ A (x + v)) d

/-- Subset sum of generator list `vs` selected by Boolean mask `mask`. -/
def cubeSubsetSum : List Nat → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | v :: vs, b :: bs => (if b then v else 0) + cubeSubsetSum vs bs

/-- Exact equivalence between the recursive definition `HasHilbertCube A d` and explicit
    `d`-dimensional affine Hilbert cubes `x_0 + {∑_{i ∈ S} v_i : S ⊆ [d]}` (`v_i ≥ 1`). -/
theorem hasHilbertCube_iff_explicit (A : Nat → Prop) :
    ∀ d : Nat, HasHilbertCube A d ↔
      ∃ (x₀ : Nat) (vs : List Nat), vs.length = d ∧ (∀ v ∈ vs, 1 ≤ v) ∧
        ∀ mask : List Bool, mask.length = d → A (x₀ + cubeSubsetSum vs mask) := by
  intro d
  induction d generalizing A with
  | zero =>
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, [], rfl, by simp, fun mask _ => by cases mask <;> simpa [cubeSubsetSum] using hx⟩
    · rintro ⟨x, vs, hlen, _, hall⟩
      cases vs with
      | nil => exact ⟨x, by simpa [cubeSubsetSum] using hall [] rfl⟩
      | cons _ _ => simp at hlen
  | succ d ih =>
    constructor
    · rintro ⟨v, hv, hrec⟩
      rcases (ih (fun x => A x ∧ A (x + v))).mp hrec with ⟨x₀, vs, hlen, hpos, hall⟩
      refine ⟨x₀, v :: vs, by simp [hlen], ?_, ?_⟩
      · intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu'
        · exact hv
        · exact hpos u hu'
      · intro mask hm
        cases mask with
        | nil => simp at hm
        | cons b bs =>
          have hpair := hall bs (by simp at hm; exact hm)
          cases b
          · simpa [cubeSubsetSum] using hpair.1
          · have heq : x₀ + (v + cubeSubsetSum vs bs) = (x₀ + cubeSubsetSum vs bs) + v := by omega
            simpa [cubeSubsetSum, heq] using hpair.2
    · rintro ⟨x₀, vs, hlen, hpos, hall⟩
      cases vs with
      | nil => simp at hlen
      | cons v vs' =>
        refine ⟨v, hpos v (List.mem_cons_self ..), ?_⟩
        apply (ih (fun x => A x ∧ A (x + v))).mpr
        refine ⟨x₀, vs', by simp at hlen; exact hlen,
          fun u hu => hpos u (List.mem_cons_of_mem v hu), fun bs hbs => ?_⟩
        constructor
        · simpa [cubeSubsetSum] using hall (false :: bs) (by simp [hbs])
        · have heq : x₀ + (v + cubeSubsetSum vs' bs) = (x₀ + cubeSubsetSum vs' bs) + v := by omega
          simpa [cubeSubsetSum, heq] using hall (true :: bs) (by simp [hbs])

/-- Shifted intersection `A ∩ (A - v)` for `v ≥ 1`. -/
def shiftInter (A : List Nat) (v : Nat) : List Nat :=
  A.filter (fun x => A.contains (x + v))

private theorem exists_pigeonhole_sum {L : List Nat} (f : Nat → Nat) (hpos : 0 < L.length) :
    ∃ v ∈ L, (L.map f).sum ≤ L.length * f v := by
  induction L with
  | nil => simp at hpos
  | cons a t ih =>
    cases t with
    | nil => exact ⟨a, List.mem_cons_self .., by simp⟩
    | cons b t' =>
      rcases ih (by simp) with ⟨w, hw, hle⟩
      by_cases hfa : f w ≤ f a
      · refine ⟨a, List.mem_cons_self .., ?_⟩
        have h1 : (b :: t').length * f w ≤ (b :: t').length * f a := Nat.mul_le_mul_left _ hfa
        calc ((a :: b :: t').map f).sum
            = f a + ((b :: t').map f).sum := by rfl
          _ ≤ f a + (b :: t').length * f w := Nat.add_le_add_left hle _
          _ ≤ f a + (b :: t').length * f a := Nat.add_le_add_left h1 _
          _ = (a :: b :: t').length * f a := by simp only [List.length_cons, Nat.succ_mul]; omega
      · refine ⟨w, List.mem_cons_of_mem a hw, ?_⟩
        calc ((a :: b :: t').map f).sum
            = f a + ((b :: t').map f).sum := by rfl
          _ ≤ f w + (b :: t').length * f w := Nat.add_le_add (by omega) hle
          _ = (a :: b :: t').length * f w := by simp only [List.length_cons, Nat.succ_mul]; omega

private theorem shiftInter_sum_eq_pairsLt {N : Nat} {A : List Nat}
    (hnd : A.Nodup) (hlt : ∀ a ∈ A, a < N) :
    (((List.range N).filter (fun v => decide (0 < v))).map (fun v => (shiftInter A v).length)).sum =
    (pairsLtList A).length := by
  let V := (List.range N).filter (fun v => decide (0 < v))
  have hL : (V.map (fun v => (shiftInter A v).length)).sum =
      (V.map (fun v => (A.map (fun a => if A.contains (a + v) then 1 else 0)).sum)).sum := by
    congr 1; apply List.map_congr_left
    intro v _; exact filter_length_eq_sum_ite A (fun a => A.contains (a + v))
  rw [hL, sum_swap]
  unfold pairsLtList
  rw [flatMap_length_sum]
  congr 1; apply List.map_congr_left
  intro a ha
  rw [List.length_map, ← filter_length_eq_sum_ite]
  -- Bijection between `V.filter (fun v => A.contains (a + v))` and `A.filter (fun b => decide (a < b))`!
  let L₁ := V.filter (fun v => A.contains (a + v))
  let L₂ := A.filter (fun b => decide (a < b))
  have hnd1 : L₁.Nodup := (List.nodup_range.filter _).filter _
  have hnd2 : L₂.Nodup := hnd.filter _
  have h12 : L₁.length ≤ L₂.length := by
    have hmap_nd : (L₁.map (fun v => a + v)).Nodup :=
      nodup_map_inj hnd1 (fun x _ y _ hxy => by omega)
    have hsub : ∀ b, b ∈ L₁.map (fun v => a + v) → b ∈ L₂ := by
      intro b hb
      simp only [List.mem_map, L₁, V, List.mem_filter, List.mem_range, decide_eq_true_eq,
        List.contains_iff_mem] at hb
      rcases hb with ⟨v, ⟨⟨_, hvpos⟩, hav⟩, rfl⟩
      simp only [L₂, List.mem_filter, decide_eq_true_eq]
      exact ⟨hav, by omega⟩
    have := nodup_length_le_of_subset hmap_nd hsub
    rwa [List.length_map] at this
  have h21 : L₂.length ≤ L₁.length := by
    have hmap_nd : (L₂.map (fun b => b - a)).Nodup :=
      nodup_map_inj hnd2 (fun x hx y hy hxy => by
        simp only [L₂, List.mem_filter, decide_eq_true_eq] at hx hy; omega)
    have hsub : ∀ v, v ∈ L₂.map (fun b => b - a) → v ∈ L₁ := by
      intro v hv
      simp only [List.mem_map, L₂, List.mem_filter, decide_eq_true_eq] at hv
      rcases hv with ⟨b, ⟨hbA, hab⟩, rfl⟩
      have hbN := hlt b hbA
      simp only [L₁, V, List.mem_filter, List.mem_range, decide_eq_true_eq, List.contains_iff_mem]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have : a + (b - a) = b := by omega
      rw [this]; exact hbA
    have := nodup_length_le_of_subset hmap_nd hsub
    rwa [List.length_map] at this
  exact Nat.le_antisymm h12 h21

/-- **Quantitative Hilbert Affine `d`-Cube Density Theorem (`∀ d : Nat, ∀ N ≥ 1`):**
    If `A ⊆ [0, N)` satisfies `|A|^(2^d) ≥ (4 * N)^(2^d - 1)`, then `A` contains an affine
    `d`-dimensional Hilbert cube `x_0 + {∑_{i ∈ S} v_i : S ⊆ [d]}` with all `v_i ≥ 1`!
    Proved purely in integer arithmetic via Cauchy–Schwarz / double-counting induction on `d`. -/
theorem hilbert_cube_density_all_d :
    ∀ (d N : Nat), 1 ≤ N → ∀ (A : List Nat),
      A.Nodup → (∀ a ∈ A, a < N) →
      (4 * N) ^ (2 ^ d - 1) ≤ A.length ^ (2 ^ d) →
      HasHilbertCube (fun x => x ∈ A) d := by
  intro d
  induction d with
  | zero =>
    intro N _ A _ _ hdens
    simp only [Nat.pow_zero, Nat.sub_self, Nat.pow_one] at hdens
    cases A with
    | nil => simp at hdens
    | cons a _ => exact ⟨a, List.mem_cons_self ..⟩
  | succ d ih =>
    intro N hN A hnd hlt hdens
    -- First show `|A| ≥ 2` and `N ≥ 2` (so `V = {1, ..., N-1}` is non-empty!)
    have hpow_ge1 : 1 ≤ 2 ^ (d + 1) - 1 := by
      have h2d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      have h2s : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hA_ge2 : 2 ≤ A.length := by
      by_cases h2 : 2 ≤ A.length
      · exact h2
      · exfalso
        have hle1 : A.length ≤ 1 := by omega
        have hApow : A.length ^ (2 ^ (d + 1)) ≤ 1 := by
          have := Nat.pow_le_pow_left hle1 (2 ^ (d + 1))
          simpa using this
        have h4N : 4 ≤ (4 * N) ^ (2 ^ (d + 1) - 1) := by
          have h1 : 4 ≤ 4 * N := by omega
          calc 4 = 4 ^ 1 := by simp
            _ ≤ 4 ^ (2 ^ (d + 1) - 1) := Nat.pow_le_pow_right (by decide) hpow_ge1
            _ ≤ (4 * N) ^ (2 ^ (d + 1) - 1) := Nat.pow_le_pow_left h1 _
        omega
    have hN_ge2 : 2 ≤ N := by
      have hleN : A.length ≤ N := by
        have := nodup_length_le_of_subset hnd (fun x hx => List.mem_range.mpr (hlt x hx))
        rwa [List.length_range] at this
      omega
    -- Double-counting over `V = (List.range N).filter (0 < ·)`
    let V := (List.range N).filter (fun v => decide (0 < v))
    have hV_len : V.length ≤ N := by
      have := List.length_filter_le (fun v => decide (0 < v)) (List.range N)
      rwa [List.length_range] at this
    have hV_pos : 0 < V.length := by
      have h1 : 1 ∈ V := by
        simp only [V, List.mem_filter, List.mem_range, decide_eq_true_eq]
        omega
      exact List.length_pos_of_mem h1
    rcases exists_pigeonhole_sum (fun v => (shiftInter A v).length) hV_pos with ⟨v, hvV, hph⟩
    have hv_pos : 1 ≤ v := by
      simp only [V, List.mem_filter, decide_eq_true_eq] at hvV
      omega
    have hsum := shiftInter_sum_eq_pairsLt hnd hlt
    have hpairs := pairsLt_two_mul_length hnd
    have h4NAv : A.length * A.length ≤ 4 * N * (shiftInter A v).length := by
      have hph' : (pairsLtList A).length ≤ V.length * (shiftInter A v).length := by
        dsimp only [V] at hph; rw [hsum] at hph; exact hph
      have h2p : (pairsLtList A).length ≤ N * (shiftInter A v).length := by
        have h1 : V.length * (shiftInter A v).length ≤ N * (shiftInter A v).length :=
          Nat.mul_le_mul_right _ hV_len
        omega
      have hquad : A.length * A.length ≤ 2 * (A.length * A.length - A.length) := by
        have hstep : A.length * 2 ≤ A.length * A.length := Nat.mul_le_mul_left A.length hA_ge2
        omega
      have h4mul : 4 * N * (shiftInter A v).length = 4 * (N * (shiftInter A v).length) :=
        Nat.mul_assoc 4 N _
      omega
    -- Raise `A.length^2 ≤ 4 * N * |A_v|` to the `2^d`-th power and cancel `(4*N)^(2^d)`!
    have h2d_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    have hpow_step : (4 * N) ^ (2 ^ d) * (4 * N) ^ (2 ^ d - 1) ≤
        (4 * N) ^ (2 ^ d) * (shiftInter A v).length ^ (2 ^ d) := by
      have hexp : 2 ^ d + (2 ^ d - 1) = 2 ^ (d + 1) - 1 := by
        rw [Nat.pow_succ]; omega
      calc (4 * N) ^ (2 ^ d) * (4 * N) ^ (2 ^ d - 1)
          = (4 * N) ^ (2 ^ d + (2 ^ d - 1)) := (Nat.pow_add (4 * N) _ _).symm
        _ = (4 * N) ^ (2 ^ (d + 1) - 1) := by rw [hexp]
        _ ≤ A.length ^ (2 ^ (d + 1)) := hdens
        _ = (A.length ^ 2) ^ (2 ^ d) := by
            rw [← Nat.pow_mul, Nat.mul_comm 2 (2 ^ d), ← Nat.pow_succ]
        _ = (A.length * A.length) ^ (2 ^ d) := by rw [Nat.pow_two]
        _ ≤ (4 * N * (shiftInter A v).length) ^ (2 ^ d) := Nat.pow_le_pow_left h4NAv _
        _ = (4 * N) ^ (2 ^ d) * (shiftInter A v).length ^ (2 ^ d) := Nat.mul_pow _ _ _
    have hAv_dens : (4 * N) ^ (2 ^ d - 1) ≤ (shiftInter A v).length ^ (2 ^ d) := by
      have hpos4N : 0 < (4 * N) ^ (2 ^ d) :=
        Nat.lt_of_lt_of_le (by decide) (Nat.one_le_pow (2 ^ d) (4 * N) (by omega))
      exact Nat.le_of_mul_le_mul_left hpow_step hpos4N
    have hsub_ih : HasHilbertCube (fun x => x ∈ shiftInter A v) d :=
      ih N hN (shiftInter A v) (hnd.filter _)
        (fun x hx => hlt x (List.mem_filter.mp hx).1) hAv_dens
    -- Lift `HasHilbertCube (· ∈ shiftInter A v) d` to `HasHilbertCube (· ∈ A) (d + 1)`!
    refine ⟨v, hv_pos, ?_⟩
    have hmono : ∀ (k : Nat) (P Q : Nat → Prop), (∀ x, P x → Q x) →
        HasHilbertCube P k → HasHilbertCube Q k := by
      intro k; induction k with
      | zero => intro P Q hPQ ⟨x, hx⟩; exact ⟨x, hPQ x hx⟩
      | succ k ihk =>
        intro P Q hPQ ⟨u, hu, hr⟩
        exact ⟨u, hu, ihk _ _ (fun x ⟨h1, h2⟩ => ⟨hPQ x h1, hPQ (x + u) h2⟩) hr⟩
    exact hmono d _ _ (fun x hx => by
      simp only [shiftInter, List.mem_filter, List.contains_iff_mem] at hx
      exact hx) hsub_ih

/-- Explicit-form corollary of `hilbert_cube_density_all_d`: outputs the base `x_0` and
    `d` positive generators `vs` whose `2^d` subset sums all lie inside `A`. -/
theorem hilbert_cube_explicit_all_d (d N : Nat) (hN : 1 ≤ N) (A : List Nat)
    (hnd : A.Nodup) (hlt : ∀ a ∈ A, a < N)
    (hdens : (4 * N) ^ (2 ^ d - 1) ≤ A.length ^ (2 ^ d)) :
    ∃ (x₀ : Nat) (vs : List Nat), vs.length = d ∧ (∀ v ∈ vs, 1 ≤ v) ∧
      ∀ mask : List Bool, mask.length = d → (x₀ + cubeSubsetSum vs mask) ∈ A :=
  (hasHilbertCube_iff_explicit (fun x => x ∈ A) d).mp
    (hilbert_cube_density_all_d d N hN A hnd hlt hdens)

end LinearFrontier.P7CombinatorialGamesAndCubes
