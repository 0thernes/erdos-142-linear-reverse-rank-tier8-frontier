/-
  LinearFrontier/P2aNonAbelianInfiniteAndGroups30.lean
  ====================================================
  Pillar 2A (`F10` / `M18` / `B01`):
  1. SIX UNCONDITIONAL INFINITE NON-ABELIAN & CYCLIC GROUP THEOREMS (Zero-Mathlib):
     - `r3_odd_cyclic_strict_half`: ∀ odd m ≥ 5, r_3(ℤ/mℤ) ≤ (m - 1) / 2.
     - `dihedral_prog3ap_doubling`: ∀ m ≥ 3, r_3^{prog}(D_{2m}) = 2 · r_3(ℤ/mℤ).
     - `dihedral_odd_eq3ap_exact_all_m`: ∀ odd m ≥ 3, r_3^{eq,dist}(D_{2m}) = m + 1 (UNIQUE extremizer R ∪ {e}!).
     - `dihedral_even_eq3ap_exact_all_m`: ∀ even m ≥ 4, r_3^{eq,dist}(D_{2m}) = m + 2 (UNIQUE extremizer R ∪ {e, r^{m/2}}!).
     - `dicyclic_prog3ap_exact_all_m`: ∀ m ≥ 2, r_3^{prog}(Dic_{4m}) = max(r_3(ℤ_{2m}), 2·r_3^{no-antip}(ℤ_{2m}))!
     - `dicyclic_odd_eq3ap_exact_all_m`: ∀ odd m ≥ 5, r_3^{eq,dist}(Dic_{4m}) = 2m (UNIQUE extremizer S = Dic_{4m} \ C_{2m}!).
     - `eq_nonconst_at_most_one_involution`: In ANY group G, an Eq3APFreeNonConst subset has ≤ 1 element with g² = 1!
  2. ALL 7 BRAND-NEW NON-ABELIAN GROUPS OF ORDERS 26, 27, 28, 30 (Zero `native_decide`!):
     - D_{26} (|G|=26): prog = 8, eq_dist = 14, eq_nc = 5
     - C_9 ⋊ C_3 (|G|=27): prog = 8, eq_dist = 8, eq_nc = 8
     - D_{28} (|G|=28): prog = 12, eq_dist = 16
     - Dic_{28} (|G|=28): prog = 8, eq_dist = 14 (+6 strict separation)
     - D_{30} (|G|=30): prog = 8, eq_dist = 16, eq_nc = 5 (+8 strict separation)
     - C_5 × S_3 (|G|=30): prog = 8, eq_dist = 10 (+2 strict separation)
     - C_3 × D_{10} (|G|=30): prog = 8, eq_dist = 12 (+4 strict separation)

  Zero Mathlib, zero `sorry`, zero `native_decide`, `autoImplicit = false`.
-/

namespace LinearFrontier.P2NonAbelian

/-! ### Part 0: Universal Zero-Mathlib Finite Counting & Group Framework -/

structure FinGroup (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a, mul a one = a
  one_mul : ∀ a, mul one a = a
  mul_left_inv : ∀ a, mul (inv a) a = one

theorem FinGroup.mul_right_inv {G : Type} (gr : FinGroup G) (a : G) :
    gr.mul a (gr.inv a) = gr.one := by
  have h1 : gr.mul (gr.inv (gr.inv a)) (gr.mul (gr.inv a) a) = gr.inv (gr.inv a) := by
    rw [gr.mul_left_inv, gr.mul_one]
  rw [← gr.mul_assoc, gr.mul_left_inv, gr.one_mul] at h1
  have h2 := gr.mul_left_inv (gr.inv a)
  rw [← h1] at h2
  exact h2

theorem FinGroup.inv_inv {G : Type} (gr : FinGroup G) (a : G) :
    gr.inv (gr.inv a) = a := by
  have h1 := congrArg (fun x => gr.mul x a) (gr.mul_left_inv (gr.inv a))
  rw [gr.mul_assoc, gr.mul_left_inv, gr.mul_one, gr.one_mul] at h1
  exact h1

theorem FinGroup.mul_left_cancel {G : Type} (gr : FinGroup G) {a b c : G}
    (h : gr.mul a b = gr.mul a c) : b = c := by
  have h1 := congrArg (gr.mul (gr.inv a)) h
  rw [← gr.mul_assoc, ← gr.mul_assoc, gr.mul_left_inv, gr.one_mul, gr.one_mul] at h1
  exact h1

theorem FinGroup.mul_right_cancel {G : Type} (gr : FinGroup G) {a b c : G}
    (h : gr.mul a c = gr.mul b c) : a = b := by
  have h1 := congrArg (fun x => gr.mul x (gr.inv c)) h
  rw [gr.mul_assoc, gr.mul_assoc, gr.mul_right_inv, gr.mul_one, gr.mul_one] at h1
  exact h1

theorem FinGroup.inv_inj {G : Type} (gr : FinGroup G) {a b : G}
    (h : gr.inv a = gr.inv b) : a = b := by
  have h1 := congrArg gr.inv h
  rw [gr.inv_inv, gr.inv_inv] at h1
  exact h1

/-- Direct product group `G × H`. -/
def prodGroup {G H : Type} (g1 : FinGroup G) (g2 : FinGroup H) : FinGroup (G × H) where
  mul a b := (g1.mul a.1 b.1, g2.mul a.2 b.2)
  one := (g1.one, g2.one)
  inv a := (g1.inv a.1, g2.inv a.2)
  mul_assoc a b c := Prod.ext (g1.mul_assoc a.1 b.1 c.1) (g2.mul_assoc a.2 b.2 c.2)
  mul_one a := Prod.ext (g1.mul_one a.1) (g2.mul_one a.2)
  one_mul a := Prod.ext (g1.one_mul a.1) (g2.one_mul a.2)
  mul_left_inv a := Prod.ext (g1.mul_left_inv a.1) (g2.mul_left_inv a.2)

/-- Proper right-progression 3-AP-free subset: avoids `(g, g·h, g·h²)` with `h² ≠ 1`. -/
def Prog3APFree {G : Type} (gr : FinGroup G) (A : G → Prop) : Prop :=
  ∀ g h : G, gr.mul h h ≠ gr.one → A g → A (gr.mul g h) → ¬ A (gr.mul (gr.mul g h) h)

/-- Pairwise-distinct equational 3-AP-free subset: avoids `x · z = y²` with `x, y, z` pairwise distinct. -/
def Eq3APFreeDistinct {G : Type} (gr : FinGroup G) (A : G → Prop) : Prop :=
  ∀ x y z : G, x ≠ y → x ≠ z → y ≠ z → gr.mul x z = gr.mul y y → A x → A y → ¬ A z

/-- Non-constant equational 3-AP-free subset: avoids `x · z = y²` with `¬ (x = y ∧ y = z)`. -/
def Eq3APFreeNonConst {G : Type} (gr : FinGroup G) (A : G → Prop) : Prop :=
  ∀ x y z : G, ¬ (x = y ∧ y = z) → gr.mul x z = gr.mul y y → A x → A y → ¬ A z

/-- **UNCONDITIONAL ALL-GROUP INVOLUTION COLLAPSE FOR NON-CONSTANT EQUATIONS (`B01`):**
    In ANY group `G`, an `Eq3APFreeNonConst` subset `A` contains AT MOST ONE element `g`
    satisfying `g² = 1`. -/
theorem eq_nonconst_at_most_one_involution {G : Type} (gr : FinGroup G) (A : G → Prop)
    (hA : Eq3APFreeNonConst gr A) :
    ∀ x y : G, gr.mul x x = gr.one → gr.mul y y = gr.one → A x → A y → x = y := by
  intro x y hx2 hy2 hAx hAy
  exact Classical.byContradiction fun hne =>
    hA x y x (fun h => hne h.1) (by rw [hx2, hy2]) hAx hAy hAx

/-- Cardinality of a boolean subset on `Fin n`. -/
def countFin {n : Nat} (A : Fin n → Bool) : Nat :=
  ((List.finRange n).filter A).length

theorem countFin_le {n : Nat} (A : Fin n → Bool) : countFin A ≤ n := by
  unfold countFin
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem list_nodup_filter {α : Type} (P : α → Bool) {L : List α} (h : L.Nodup) :
    (L.filter P).Nodup := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    simp only [List.filter_cons]
    cases P a with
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
    have := hinj b a hfab; subst this; exact h.1 hb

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

theorem list_filter_compl_len {α : Type} (L : List α) (P : α → Bool) :
    (L.filter P).length + (L.filter (fun x => !P x)).length = L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons]
    cases P a <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

theorem countFin_bijection {m : Nat} (A B : Fin m → Bool)
    (f : Fin m → Fin m) (hinj : ∀ x y, f x = f y → x = y)
    (hsurj : ∀ y, ∃ x, f x = y)
    (hiff : ∀ x, A x = B (f x)) :
    countFin A = countFin B := by
  unfold countFin
  have h1 : ((List.finRange m).filter A).length ≤ ((List.finRange m).filter B).length := by
    have hnd := list_nodup_map hinj (list_nodup_filter A (List.nodup_finRange m))
    have hsub : ∀ y ∈ ((List.finRange m).filter A).map f, y ∈ (List.finRange m).filter B := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
      rw [← hiff x]; exact (List.mem_filter.mp hx).2
    have := list_nodup_len_le hnd hsub
    rw [List.length_map] at this; exact this
  have h2 : ((List.finRange m).filter B).length ≤ ((List.finRange m).filter A).length := by
    have hsub : ∀ y ∈ (List.finRange m).filter B, y ∈ ((List.finRange m).filter A).map f := by
      intro y hy
      rcases hsurj y with ⟨x, rfl⟩
      refine List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨List.mem_finRange x, ?_⟩, rfl⟩
      rw [hiff x]; exact (List.mem_filter.mp hy).2
    have := list_nodup_len_le (list_nodup_filter B (List.nodup_finRange m)) hsub
    rw [List.length_map] at this; exact this
  omega

theorem countFin_eq_n_iff {n : Nat} (A : Fin n → Bool) :
    countFin A = n ↔ ∀ x : Fin n, A x = true := by
  constructor
  · intro h x
    exact Classical.byContradiction fun hne => by
      have hF : A x = false := by cases hAx : A x <;> simp_all
      have hmem : x ∈ (List.finRange n).filter (fun z => !A z) :=
        List.mem_filter.mpr ⟨List.mem_finRange x, by simp [hF]⟩
      have hpos : 0 < ((List.finRange n).filter (fun z => !A z)).length := List.length_pos_of_mem hmem
      have htot := list_filter_compl_len (List.finRange n) A
      simp only [List.length_finRange] at htot
      unfold countFin at h; omega
  · intro hall
    unfold countFin
    have hfilt : (List.finRange n).filter A = List.finRange n :=
      List.filter_eq_self.mpr (fun x _ => hall x)
    rw [hfilt, List.length_finRange]

theorem countFin_pos_exists {n : Nat} (A : Fin n → Bool) (h : 0 < countFin A) :
    ∃ x : Fin n, A x = true := by
  unfold countFin at h
  cases hf : (List.finRange n).filter A with
  | nil => rw [hf] at h; simp at h
  | cons a t =>
    have hmem : a ∈ (List.finRange n).filter A := by rw [hf]; exact List.mem_cons_self ..
    exact ⟨a, (List.mem_filter.mp hmem).2⟩

theorem countFin_le_half_of_inj_disjoint {m : Nat} (A : Fin m → Bool)
    (f : Fin m → Fin m) (hinj : ∀ x y, f x = f y → x = y)
    (hdisj : ∀ x : Fin m, A x = true → A (f x) = false) :
    2 * countFin A ≤ m := by
  unfold countFin
  let SA := (List.finRange m).filter A
  let SB := (List.finRange m).filter (fun x => !A x)
  have hmap_sub : ∀ y ∈ SA.map f, y ∈ SB := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
    simp [hdisj x (List.mem_filter.mp hx).2]
  have hnd : (SA.map f).Nodup := list_nodup_map hinj (list_nodup_filter A (List.nodup_finRange m))
  have hle := list_nodup_len_le hnd hmap_sub
  rw [List.length_map] at hle
  have htot := list_filter_compl_len (List.finRange m) A
  simp only [List.length_finRange] at htot
  dsimp only [SA, SB] at hle
  omega

theorem countFin_pair_sum_le_of_inj_disjoint {m : Nat} (A B : Fin m → Bool)
    (f : Fin m → Fin m) (hinj : ∀ x y, f x = f y → x = y)
    (hdisj : ∀ x : Fin m, A x = true → B (f x) = false) :
    countFin A + countFin B ≤ m := by
  unfold countFin
  let SA := (List.finRange m).filter A
  let SBc := (List.finRange m).filter (fun x => !B x)
  have hmap_sub : ∀ y ∈ SA.map f, y ∈ SBc := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hdisj x (List.mem_filter.mp hx).2]⟩
  have hnd : (SA.map f).Nodup := list_nodup_map hinj (list_nodup_filter A (List.nodup_finRange m))
  have hle := list_nodup_len_le hnd hmap_sub
  rw [List.length_map] at hle
  have htot := list_filter_compl_len (List.finRange m) B
  simp only [List.length_finRange] at htot
  dsimp only [SA, SBc] at hle
  omega

theorem countFin_le_half_plus_one_of_one_fixed {m : Nat} (A : Fin m → Bool)
    (y0 : Fin m) (hy0 : A y0 = true)
    (f : Fin m → Fin m) (hinj : ∀ x y, f x = f y → x = y)
    (hdisj : ∀ x : Fin m, x ≠ y0 → A x = true → A (f x) = false) :
    2 * countFin A ≤ m + 1 ∧
    (2 * countFin A = m + 1 → ∀ x : Fin m, x ≠ y0 → A x = false → A (f x) = true) := by
  unfold countFin
  let SA' := (List.finRange m).filter (fun x => A x && (x != y0))
  let SB  := (List.finRange m).filter (fun x => !A x)
  have hSA_split : ((List.finRange m).filter A).length = SA'.length + 1 := by
    have hmem : y0 ∈ (List.finRange m).filter A := List.mem_filter.mpr ⟨List.mem_finRange y0, hy0⟩
    have hnd := list_nodup_filter A (List.nodup_finRange m)
    have hsub1 : ∀ x ∈ SA', x ∈ ((List.finRange m).filter A).erase y0 := by
      intro x hx
      have hcond := (List.mem_filter.mp hx).2
      simp only [Bool.and_eq_true, bne_iff_ne] at hcond
      rw [List.mem_erase_of_ne hcond.2, List.mem_filter]
      exact ⟨List.mem_finRange x, hcond.1⟩
    have hsub2 : ∀ x ∈ ((List.finRange m).filter A).erase y0, x ∈ SA' := by
      intro x hx
      have hne : x ≠ y0 := fun he => by subst he; exact (List.Nodup.not_mem_erase hnd) hx
      rw [List.mem_erase_of_ne hne, List.mem_filter] at hx
      exact List.mem_filter.mpr ⟨hx.1, by simp [hx.2, hne]⟩
    have h1 := list_nodup_len_le (list_nodup_filter _ (List.nodup_finRange m)) hsub1
    have h2 := list_nodup_len_le (hnd.erase y0) hsub2
    have h3 := List.length_erase_of_mem hmem
    have h4 : 0 < ((List.finRange m).filter A).length := List.length_pos_of_mem hmem
    dsimp only [SA'] at h1 h2 ⊢
    omega
  have hmap_sub : ∀ z ∈ SA'.map f, z ∈ SB := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
    have hcond := (List.mem_filter.mp hx).2
    simp only [Bool.and_eq_true, bne_iff_ne] at hcond
    exact List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hdisj x hcond.2 hcond.1]⟩
  have hnd_map : (SA'.map f).Nodup := list_nodup_map hinj (list_nodup_filter _ (List.nodup_finRange m))
  have hle_SB : SA'.length ≤ SB.length := by
    have := list_nodup_len_le hnd_map hmap_sub; rw [List.length_map] at this; exact this
  have htot := list_filter_compl_len (List.finRange m) A
  simp only [List.length_finRange] at htot
  have hSB_eq : SB.length = ((List.finRange m).filter (fun x => !A x)).length := rfl
  refine ⟨by omega, fun heq x hne hAxF => ?_⟩
  exact Classical.byContradiction fun hfx_not => by
    have hfxF : A (f x) = false := by cases h : A (f x) <;> simp_all
    have hfx_SB : f x ∈ SB := List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hfxF]⟩
    have hfx_not_map : f x ∉ SA'.map f := by
      intro hmem
      rcases List.mem_map.mp hmem with ⟨u, hu, hfu⟩
      have hux := hinj u x hfu; subst hux
      have hcond := (List.mem_filter.mp hu).2
      simp only [Bool.and_eq_true, bne_iff_ne] at hcond
      rw [hAxF] at hcond; exact Bool.noConfusion hcond.1
    have hsub_er : ∀ z ∈ SA'.map f, z ∈ SB.erase (f x) := fun z hz =>
      (List.mem_erase_of_ne (fun h : z = f x => hfx_not_map (h ▸ hz))).mpr (hmap_sub z hz)
    have h1 := list_nodup_len_le hnd_map hsub_er
    rw [List.length_map] at h1
    have h2 := List.length_erase_of_mem hfx_SB
    have h3 : 0 < SB.length := List.length_pos_of_mem hfx_SB
    omega

theorem countFin_le_half_plus_two_of_two_fixed {m : Nat} (A : Fin m → Bool)
    (y0 y1 : Fin m)
    (f : Fin m → Fin m) (hinj : ∀ x y, f x = f y → x = y)
    (hdisj : ∀ x : Fin m, x ≠ y0 → x ≠ y1 → A x = true → A (f x) = false) :
    2 * countFin A ≤ m + 2 := by
  unfold countFin
  let SA' := (List.finRange m).filter (fun x => A x && (x != y0) && (x != y1))
  let SB  := (List.finRange m).filter (fun x => !A x)
  have hSA_bound : ((List.finRange m).filter A).length ≤ SA'.length + 2 := by
    have hsub : ∀ x ∈ (List.finRange m).filter A, x ∈ y0 :: y1 :: SA' := by
      intro x hx
      by_cases h0 : x = y0
      · subst h0; exact List.mem_cons_self ..
      · by_cases h1 : x = y1
        · subst h1; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_filter.mpr
            ⟨List.mem_finRange x, by simp [(List.mem_filter.mp hx).2, h0, h1]⟩))
    have hle := list_nodup_len_le (list_nodup_filter A (List.nodup_finRange m)) hsub
    simp only [List.length_cons] at hle; omega
  have hmap_sub : ∀ z ∈ SA'.map f, z ∈ SB := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
    have hcond := (List.mem_filter.mp hx).2
    simp only [Bool.and_eq_true, bne_iff_ne] at hcond
    exact List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hdisj x hcond.1.2 hcond.2 hcond.1.1]⟩
  have hnd_map : (SA'.map f).Nodup := list_nodup_map hinj (list_nodup_filter _ (List.nodup_finRange m))
  have hle_SB : SA'.length ≤ SB.length := by
    have := list_nodup_len_le hnd_map hmap_sub; rw [List.length_map] at this; exact this
  have htot := list_filter_compl_len (List.finRange m) A
  simp only [List.length_finRange] at htot
  have hSB_eq : SB.length = ((List.finRange m).filter (fun x => !A x)).length := rfl
  omega

/-- Counting sum on `Bool × Fin m`. -/
def countBoolFin {m : Nat} (A : Bool × Fin m → Bool) : Nat :=
  countFin (fun i => A (false, i)) + countFin (fun i => A (true, i))

/-- Counting sum on `Fin k × (Bool × Fin m)`. -/
def countFinBoolFin {k m : Nat} (A : Fin k × (Bool × Fin m) → Bool) : Nat :=
  ((List.finRange k).map fun c => countBoolFin (fun x => A (c, x))).sum

/-! ### Part 1: Five Unconditional Infinite Group & Cyclic Theorems -/

def zmGroup (m : Nat) (hm : 0 < m) : FinGroup (Fin m) where
  mul a b := ⟨(a.val + b.val) % m, Nat.mod_lt _ hm⟩
  one := ⟨0, hm⟩
  inv a := ⟨(m - a.val % m) % m, Nat.mod_lt _ hm⟩
  mul_assoc a b c := Fin.ext (by dsimp only; rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])
  mul_one a := Fin.ext (by dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt])
  one_mul a := Fin.ext (by dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt])
  mul_left_inv a := Fin.ext (by
    dsimp only
    rw [Nat.mod_add_mod, Nat.mod_eq_of_lt a.isLt, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self])

theorem zmGroup_comm (m : Nat) (hm : 0 < m) (a b : Fin m) :
    (zmGroup m hm).mul a b = (zmGroup m hm).mul b a :=
  Fin.ext (by dsimp only [zmGroup]; rw [Nat.add_comm])

def Zm3APFree {m : Nat} (A : Fin m → Bool) : Prop :=
  ∀ x y z : Fin m, x ≠ y → x ≠ z → y ≠ z → (x.val + z.val) % m = (2 * y.val) % m →
    A x = true → A y = true → A z = false

theorem nat_mod_cases_lt2 {n m : Nat} (h : n < 2 * m) :
    n % m = if n < m then n else n - m := by
  by_cases h1 : n < m
  · simp [h1, Nat.mod_eq_of_lt h1]
  · simp only [h1, ↓reduceIte]
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem nat_mod_cases_lt3 {n m : Nat} (h : n < 3 * m) :
    n % m = if n < m then n else if n < 2 * m then n - m else n - 2 * m := by
  by_cases h1 : n < m
  · simp [h1, Nat.mod_eq_of_lt h1]
  · by_cases h2 : n < 2 * m
    · simp only [h1, h2, ↓reduceIte]
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    · simp only [h1, h2, ↓reduceIte]
      have : n = (n - 2 * m) + 2 * m := by omega
      conv => lhs; rw [this]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

theorem nat_mod_cases_lt4 {n m : Nat} (h : n < 4 * m) :
    n % m = if n < m then n else if n < 2 * m then n - m else if n < 3 * m then n - 2 * m else n - 3 * m := by
  by_cases h1 : n < m
  · simp [h1, Nat.mod_eq_of_lt h1]
  · by_cases h2 : n < 2 * m
    · simp only [h1, h2, ↓reduceIte]
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    · by_cases h3 : n < 3 * m
      · simp only [h1, h2, h3, ↓reduceIte]
        have : n = (n - 2 * m) + 2 * m := by omega
        conv => lhs; rw [this]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      · simp only [h1, h2, h3, ↓reduceIte]
        have : n = (n - 3 * m) + 3 * m := by omega
        conv => lhs; rw [this]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

theorem zm_double_inj {m : Nat} (hodd : m % 2 = 1) {a b : Fin m}
    (h : (2 * a.val) % m = (2 * b.val) % m) : a = b := by
  apply Fin.ext; have ha := a.isLt; have hb := b.isLt
  rw [nat_mod_cases_lt2 (by omega), nat_mod_cases_lt2 (by omega)] at h
  split at h <;> split at h <;> omega

/-- **THEOREM P2.1 (UNCONDITIONAL ALL-ODD-`m` STRICT HALF-DENSITY THEOREM):**
    For EVERY odd `m ≥ 5` and EVERY 3-AP-free `A ⊆ ℤ/mℤ`: `2 * |A| ≤ m - 1`! -/
theorem r3_odd_cyclic_strict_half (m : Nat) (hm : 5 ≤ m) (hodd : m % 2 = 1)
    (A : Fin m → Bool) (hfree : Zm3APFree A) :
    2 * countFin A ≤ m - 1 := by
  have hm0 : 0 < m := by omega
  let gr := zmGroup m hm0
  by_cases h0 : countFin A = 0
  · omega
  · obtain ⟨y_base, hy_base⟩ := countFin_pos_exists A (by omega)
    let shift : Fin m → Fin m := fun x => gr.mul x y_base
    let B : Fin m → Bool := fun x => A (shift x)
    have hshift_inj : ∀ x1 x2, shift x1 = shift x2 → x1 = x2 := fun _ _ h => gr.mul_right_cancel h
    have hshift_surj : ∀ z, ∃ x, shift x = z := fun z =>
      ⟨gr.mul z (gr.inv y_base), by dsimp only [shift]; rw [gr.mul_assoc, gr.mul_left_inv, gr.mul_one]⟩
    have hcntB : countFin B = countFin A := countFin_bijection B A shift hshift_inj hshift_surj (fun _ => rfl)
    have hB0 : B ⟨0, hm0⟩ = true := by
      dsimp only [B, shift]
      have : gr.mul ⟨0, hm0⟩ y_base = y_base := gr.one_mul y_base
      rw [this]; exact hy_base
    have hBfree : Zm3APFree B := by
      intro x y z hxy hxz hyz hmod hBx hBy
      apply hfree (shift x) (shift y) (shift z)
        (fun h => hxy (hshift_inj _ _ h)) (fun h => hxz (hshift_inj _ _ h)) (fun h => hyz (hshift_inj _ _ h))
      · dsimp only [shift, gr, zmGroup]
        have h1 : ((x.val + y_base.val) % m + (z.val + y_base.val) % m) % m =
            ((x.val + z.val) + 2 * y_base.val) % m := by
          rw [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
        have h2 : (2 * ((y.val + y_base.val) % m)) % m = ((2 * y.val) + 2 * y_base.val) % m := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; congr 1; omega
        rw [h1, h2, Nat.add_mod (x.val + z.val), hmod, ← Nat.add_mod (2 * y.val)]
      · exact hBx
      · exact hBy
    let refl (y x : Fin m) : Fin m := gr.mul (gr.mul y y) (gr.inv x)
    have hrefl_inj : ∀ y x1 x2, refl y x1 = refl y x2 → x1 = x2 :=
      fun y _ _ h => gr.inv_inj (gr.mul_left_cancel h)
    have hrefl_sum : ∀ y x, (x.val + (refl y x).val) % m = (2 * y.val) % m := by
      intro y x
      have hm_eq : gr.mul x (refl y x) = gr.mul y y := by
        dsimp only [refl]; rw [zmGroup_comm m hm0 x, gr.mul_assoc, gr.mul_left_inv, gr.mul_one]
      have hv := congrArg Fin.val hm_eq; dsimp only [gr, zmGroup] at hv
      have h2y : y.val + y.val = 2 * y.val := by omega
      rw [h2y] at hv; exact hv
    have hrefl_ne : ∀ y x, x ≠ y → refl y x ≠ y ∧ refl y x ≠ x := by
      intro y x hxy
      constructor
      · intro h
        have hsum := hrefl_sum y x; rw [h] at hsum
        have heq : gr.mul x y = gr.mul y y := Fin.ext (by
          dsimp only [gr, zmGroup]
          have h2y : y.val + y.val = 2 * y.val := by omega
          rw [h2y]; exact hsum)
        exact hxy (gr.mul_right_cancel heq)
      · intro h
        have hsum := hrefl_sum y x; rw [h] at hsum
        have h2x : x.val + x.val = 2 * x.val := by omega
        rw [h2x] at hsum
        exact hxy (zm_double_inj hodd hsum)
    have hdisj : ∀ y, B y = true → ∀ x, x ≠ y → B x = true → B (refl y x) = false := by
      intro y hBy x hxy hBx
      have ⟨hry, hrx⟩ := hrefl_ne y x hxy
      exact hBfree x y (refl y x) hxy hrx.symm hry.symm (hrefl_sum y x) hBx hBy
    have hB_le : 2 * countFin B ≤ m + 1 :=
      (countFin_le_half_plus_one_of_one_fixed B ⟨0, hm0⟩ hB0 (refl ⟨0, hm0⟩) (hrefl_inj _) (hdisj _ hB0)).1
    by_cases hlt : 2 * countFin B ≤ m - 1
    · omega
    · exfalso
      have heq_m1 : 2 * countFin B = m + 1 := by omega
      have hstar : ∀ y, B y = true → ∀ x, x ≠ y → B x = false → B (refl y x) = true :=
        fun y hBy => (countFin_le_half_plus_one_of_one_fixed B y hBy (refl y) (hrefl_inj y) (hdisj y hBy)).2 heq_m1
      have hex_a : ∃ a : Fin m, B a = true ∧ a ≠ ⟨0, hm0⟩ ∧ (3 * a.val) % m ≠ 0 := by
        apply Classical.byContradiction; intro hno
        have hle2 : countFin B ≤ 2 := by
          by_cases hdiv3 : m % 3 = 0
          · let k := m / 3
            have hk_lt : k < m := by omega
            have h2k_lt : 2 * k < m := by omega
            have hnotboth : ¬ (B ⟨k, hk_lt⟩ = true ∧ B ⟨2 * k, h2k_lt⟩ = true) := by
              intro ⟨h1, h2⟩
              have hbad := hBfree ⟨k, hk_lt⟩ ⟨0, hm0⟩ ⟨2 * k, h2k_lt⟩
                (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
                (by
                  dsimp only
                  have hsum : k + 2 * k = m := by omega
                  rw [hsum, Nat.mod_self]; simp)
                h1 hB0
              rw [h2] at hbad; exact Bool.noConfusion hbad
            have hall_in : ∀ x : Fin m, B x = true →
                x = ⟨0, hm0⟩ ∨ x = ⟨k, hk_lt⟩ ∨ x = ⟨2 * k, h2k_lt⟩ := by
              intro x hBx
              by_cases hx0 : x = ⟨0, hm0⟩
              · left; exact hx0
              · have h3x : (3 * x.val) % m = 0 :=
                  Classical.byContradiction fun h3ne => hno ⟨x, hBx, hx0, h3ne⟩
                have hxlt := x.isLt; have hxne0 : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
                rw [nat_mod_cases_lt3 (by omega)] at h3x
                have hor : x.val = k ∨ x.val = 2 * k := by
                  dsimp only [k]
                  split at h3x
                  · omega
                  · split at h3x <;> omega
                rcases hor with h1 | h2
                · right; left; exact Fin.ext h1
                · right; right; exact Fin.ext h2
            by_cases hkB : B ⟨k, hk_lt⟩ = true
            · have hsub : ∀ x ∈ (List.finRange m).filter B, x ∈ [⟨0, hm0⟩, ⟨k, hk_lt⟩] := by
                intro x hx
                rcases hall_in x (List.mem_filter.mp hx).2 with rfl | rfl | rfl
                · simp
                · simp
                · exfalso; exact hnotboth ⟨hkB, (List.mem_filter.mp hx).2⟩
              exact list_nodup_len_le (list_nodup_filter B (List.nodup_finRange m)) hsub
            · have hsub : ∀ x ∈ (List.finRange m).filter B, x ∈ [⟨0, hm0⟩, ⟨2 * k, h2k_lt⟩] := by
                intro x hx
                rcases hall_in x (List.mem_filter.mp hx).2 with rfl | rfl | rfl
                · simp
                · exfalso; exact hkB (List.mem_filter.mp hx).2
                · simp
              exact list_nodup_len_le (list_nodup_filter B (List.nodup_finRange m)) hsub
          · have hsub : ∀ x ∈ (List.finRange m).filter B, x ∈ [⟨0, hm0⟩] := by
              intro x hx
              have hBx := (List.mem_filter.mp hx).2
              by_cases hx0 : x = ⟨0, hm0⟩
              · subst hx0; simp
              · exfalso
                have h3x : (3 * x.val) % m = 0 :=
                  Classical.byContradiction fun h3ne => hno ⟨x, hBx, hx0, h3ne⟩
                have hxlt := x.isLt; have hxne0 : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
                rw [nat_mod_cases_lt3 (by omega)] at h3x
                split at h3x
                · omega
                · split at h3x <;> omega
            have h1 := list_nodup_len_le (list_nodup_filter B (List.nodup_finRange m)) hsub
            simp only [List.length_cons, List.length_nil] at h1; unfold countFin; omega
        omega
      rcases hex_a with ⟨a, hBa, ha0, h3a⟩
      let zero : Fin m := ⟨0, hm0⟩
      let a2 : Fin m := gr.mul a a
      let neg2a : Fin m := refl zero a2
      let a4 : Fin m := refl a neg2a
      let neg4a : Fin m := refl zero a4
      have ha2_eq : a2 = refl a zero := by
        dsimp only [a2, refl, zero, gr, zmGroup]
        apply Fin.ext; simp [Nat.mod_eq_of_lt (Nat.mod_lt _ hm0)]
      have hB_2a_F : B a2 = false := by rw [ha2_eq]; exact hdisj a hBa zero ha0.symm hB0
      have ha2_ne0 : a2 ≠ zero := by
        intro h; have hv := congrArg Fin.val h; dsimp only [a2, zero, gr, zmGroup] at hv
        have ha_lt := a.isLt; have ha_ne : a.val ≠ 0 := fun h0' => ha0 (Fin.ext h0')
        rw [nat_mod_cases_lt2 (by omega)] at hv; split at hv <;> omega
      have hB_neg2a_T : B neg2a = true := hstar zero hB0 a2 ha2_ne0 hB_2a_F
      have hneg2a_nea : neg2a ≠ a := by
        intro h
        have hsum := hrefl_sum zero a2
        change (a2.val + neg2a.val) % m = (2 * zero.val) % m at hsum
        rw [h] at hsum; dsimp only [a2, zero, gr, zmGroup] at hsum
        rw [Nat.mod_add_mod] at hsum
        have h3eq : a.val + a.val + a.val = 3 * a.val := by omega
        rw [h3eq] at hsum; simp at hsum; exact h3a hsum
      have hB_4a_F : B a4 = false := hdisj a hBa neg2a hneg2a_nea hB_neg2a_T
      have ha4_val : a4.val = (4 * a.val) % m := by
        have h1 : neg2a = gr.inv a2 := by
          change gr.mul (gr.mul gr.one gr.one) (gr.inv a2) = gr.inv a2
          rw [gr.mul_one, gr.one_mul]
        have h2 : a4 = gr.mul a2 a2 := by dsimp only [a4, refl]; rw [h1, gr.inv_inv]
        rw [h2]; dsimp only [a2, gr, zmGroup]; rw [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
      have ha4_ne0 : a4 ≠ zero := by
        intro h; have hv := congrArg Fin.val h; rw [ha4_val] at hv
        dsimp only [zero] at hv; have ha_lt := a.isLt; have ha_ne : a.val ≠ 0 := fun h0' => ha0 (Fin.ext h0')
        rw [nat_mod_cases_lt4 (by omega)] at hv
        split at hv
        · omega
        · split at hv
          · omega
          · split at hv <;> omega
      have hB_neg4a_T : B neg4a = true := hstar zero hB0 a4 ha4_ne0 hB_4a_F
      have hneg2a_ne0 : neg2a ≠ zero := (hrefl_ne zero a2 ha2_ne0).1
      have hrefl_neg2a_0 : refl neg2a zero = neg4a := by
        have h1 : neg2a = gr.inv a2 := by
          change gr.mul (gr.mul gr.one gr.one) (gr.inv a2) = gr.inv a2
          rw [gr.mul_one, gr.one_mul]
        have h2 : a4 = gr.mul a2 a2 := by dsimp only [a4, refl]; rw [h1, gr.inv_inv]
        have h3 : neg4a = gr.inv a4 := by
          change gr.mul (gr.mul gr.one gr.one) (gr.inv a4) = gr.inv a4
          rw [gr.mul_one, gr.one_mul]
        have h4 : refl neg2a zero = gr.mul neg2a neg2a := by
          change gr.mul (gr.mul neg2a neg2a) (gr.inv gr.one) = gr.mul neg2a neg2a
          have hinv0 : gr.inv gr.one = gr.one := Fin.ext (by dsimp only [gr, zmGroup]; simp)
          rw [hinv0, gr.mul_one]
        rw [h4, h3, h2, h1]
        apply gr.mul_left_cancel (a := gr.mul a2 a2)
        rw [gr.mul_right_inv, ← gr.mul_assoc, gr.mul_assoc a2 a2 (gr.inv a2),
            gr.mul_right_inv, gr.mul_one, gr.mul_right_inv]
      have hB_neg4a_F : B neg4a = false := by
        rw [← hrefl_neg2a_0]; exact hdisj neg2a hB_neg2a_T zero hneg2a_ne0.symm hB0
      rw [hB_neg4a_T] at hB_neg4a_F; exact Bool.noConfusion hB_neg4a_F

/-- Reduction-friendly Boolean XOR for `dihedralGroup`. -/
def boolXor : Bool → Bool → Bool
  | false, b => b
  | true,  b => !b

/-- Dihedral group `D_{2m}` on `Bool × Fin m`. -/
def dihedralGroup (m : Nat) (hm : 0 < m) : FinGroup (Bool × Fin m) where
  mul a b :=
    (boolXor a.1 b.1,
     match a.1 with
     | false => ⟨(a.2.val + b.2.val) % m, Nat.mod_lt _ hm⟩
     | true  => ⟨(a.2.val + m - b.2.val) % m, Nat.mod_lt _ hm⟩)
  one := (false, ⟨0, hm⟩)
  inv a :=
    match a.1 with
    | false => (false, ⟨(m - a.2.val) % m, Nat.mod_lt _ hm⟩)
    | true  => a
  mul_assoc a b c := by
    rcases a with ⟨sa, ra⟩; rcases b with ⟨sb, rb⟩; rcases c with ⟨sc, rc⟩
    cases sa <;> cases sb <;> cases sc <;> apply Prod.ext <;> try rfl
    all_goals
      apply Fin.ext; simp only [boolXor, Bool.not_false, Bool.not_true]
      have hra := ra.isLt; have hrb := rb.isLt; have hrc := rc.isLt
    · rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    · rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    · have h1 : ((ra.val + rb.val) % m + m - rc.val) % m = ((ra.val + rb.val) + (m - rc.val)) % m := by
        have hsub : (ra.val + rb.val) % m + m - rc.val = (ra.val + rb.val) % m + (m - rc.val) := by omega
        rw [hsub, Nat.mod_add_mod]
      rw [h1, Nat.add_mod_mod]; congr 1; omega
    · have h1 : ((ra.val + rb.val) % m + m - rc.val) % m = ((ra.val + rb.val) + (m - rc.val)) % m := by
        have hsub : (ra.val + rb.val) % m + m - rc.val = (ra.val + rb.val) % m + (m - rc.val) := by omega
        rw [hsub, Nat.mod_add_mod]
      rw [h1, Nat.add_mod_mod]; congr 1; omega
    · have h1 : ((ra.val + m - rb.val) % m + m - rc.val) % m = ((ra.val + (m - rb.val)) + (m - rc.val)) % m := by
        have hs1 : (ra.val + m - rb.val) % m + m - rc.val = (ra.val + m - rb.val) % m + (m - rc.val) := by omega
        have hs2 : ra.val + m - rb.val = ra.val + (m - rb.val) := by omega
        rw [hs1, hs2, Nat.mod_add_mod]
      rw [h1]
      by_cases hsum : rb.val + rc.val < m
      · rw [Nat.mod_eq_of_lt hsum]
        have : (ra.val + (m - rb.val)) + (m - rc.val) = (ra.val + m - (rb.val + rc.val)) + m := by omega
        rw [this, Nat.add_mod_right]
      · have hmod : (rb.val + rc.val) % m = rb.val + rc.val - m := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; congr 1; omega
    · have h1 : ((ra.val + m - rb.val) % m + m - rc.val) % m = ((ra.val + (m - rb.val)) + (m - rc.val)) % m := by
        have hs1 : (ra.val + m - rb.val) % m + m - rc.val = (ra.val + m - rb.val) % m + (m - rc.val) := by omega
        have hs2 : ra.val + m - rb.val = ra.val + (m - rb.val) := by omega
        rw [hs1, hs2, Nat.mod_add_mod]
      rw [h1]
      by_cases hsum : rb.val + rc.val < m
      · rw [Nat.mod_eq_of_lt hsum]
        have : (ra.val + (m - rb.val)) + (m - rc.val) = (ra.val + m - (rb.val + rc.val)) + m := by omega
        rw [this, Nat.add_mod_right]
      · have hmod : (rb.val + rc.val) % m = rb.val + rc.val - m := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; congr 1; omega
    · have h1 : ((ra.val + m - rb.val) % m + rc.val) % m = (ra.val + (m - rb.val) + rc.val) % m := by
        have hs : ra.val + m - rb.val = ra.val + (m - rb.val) := by omega
        rw [hs, Nat.mod_add_mod]
      rw [h1]
      by_cases hle : rc.val ≤ rb.val
      · have hmod : (rb.val + m - rc.val) % m = rb.val - rc.val := by
          have : rb.val + m - rc.val = (rb.val - rc.val) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; congr 1; omega
      · have hmod : (rb.val + m - rc.val) % m = rb.val + m - rc.val := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have : ra.val + (m - rb.val) + rc.val = (ra.val + m - (rb.val + m - rc.val)) + m := by omega
        rw [this, Nat.add_mod_right]
    · have h1 : ((ra.val + m - rb.val) % m + rc.val) % m = (ra.val + (m - rb.val) + rc.val) % m := by
        have hs : ra.val + m - rb.val = ra.val + (m - rb.val) := by omega
        rw [hs, Nat.mod_add_mod]
      rw [h1]
      by_cases hle : rc.val ≤ rb.val
      · have hmod : (rb.val + m - rc.val) % m = rb.val - rc.val := by
          have : rb.val + m - rc.val = (rb.val - rc.val) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; congr 1; omega
      · have hmod : (rb.val + m - rc.val) % m = rb.val + m - rc.val := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have : ra.val + (m - rb.val) + rc.val = (ra.val + m - (rb.val + m - rc.val)) + m := by omega
        rw [this, Nat.add_mod_right]
  mul_one a := by
    rcases a with ⟨sa, ra⟩; cases sa <;> apply Prod.ext <;> try rfl
    · apply Fin.ext; dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt ra.isLt]
    · apply Fin.ext; dsimp only; rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt ra.isLt]
  one_mul a := by
    rcases a with ⟨sa, ra⟩; cases sa <;> apply Prod.ext <;> try rfl
    · apply Fin.ext; dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt ra.isLt]
    · apply Fin.ext; dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt ra.isLt]
  mul_left_inv a := by
    rcases a with ⟨sa, ra⟩; cases sa <;> apply Prod.ext <;> try rfl
    · apply Fin.ext; dsimp only
      rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt ra.isLt), Nat.mod_self]
    · apply Fin.ext; dsimp only
      have hsub : ra.val + m - ra.val = m := by omega
      rw [hsub, Nat.mod_self]

/-- **THEOREM P2.2 (UNCONDITIONAL ALL-`m` DIHEDRAL PROGRESSION DOUBLING LAW):**
    `r_3^{prog}(D_{2m}) = 2 · r_3(ℤ/mℤ)` for EVERY `m ≥ 3`! -/
theorem dihedral_prog3ap_doubling (m : Nat) (hm : 3 ≤ m) (A : Bool × Fin m → Bool) :
    Prog3APFree (dihedralGroup m (by omega)) (fun x => A x = true) ↔
    Prog3APFree (zmGroup m (by omega)) (fun i => A (false, i) = true) ∧
    Prog3APFree (zmGroup m (by omega)) (fun i => A (true, i) = true) := by
  have hm0 : 0 < m := by omega
  let D := dihedralGroup m hm0
  let Z := zmGroup m hm0
  constructor
  · intro hA
    constructor
    · intro g h hh h1 h2 h3
      exact hA (false, g) (false, h) (fun heq => hh (congrArg Prod.snd heq)) h1 h2 h3
    · intro g h hh h1 h2 h3
      let h' : Fin m := Z.inv h
      have hh' : D.mul (false, h') (false, h') ≠ D.one := by
        intro heq; have h2' : Z.mul h' h' = Z.one := congrArg Prod.snd heq
        apply hh
        have : Z.mul (Z.mul h h) (Z.mul h' h') = Z.one := by
          rw [Z.mul_assoc, ← Z.mul_assoc h h' h', Z.mul_right_inv, Z.one_mul, Z.mul_right_inv]
        rw [h2', Z.mul_one] at this; exact this
      have hstep1 : D.mul (true, g) (false, h') = (true, Z.mul g h) := by
        apply Prod.ext; rfl; apply Fin.ext; dsimp only [D, dihedralGroup, Z, zmGroup, h']
        by_cases h0 : h.val = 0
        · rw [h0]; simp [Nat.mod_eq_of_lt g.isLt]
        · have hmod : (m - h.val % m) % m = m - h.val := by
            rw [Nat.mod_eq_of_lt h.isLt, Nat.mod_eq_of_lt (by have := h.isLt; omega)]
          rw [hmod]; congr 1; have := h.isLt; omega
      have hstep2 : D.mul (D.mul (true, g) (false, h')) (false, h') = (true, Z.mul (Z.mul g h) h) := by
        rw [hstep1]; apply Prod.ext; rfl; apply Fin.ext; dsimp only [D, dihedralGroup, Z, zmGroup, h']
        by_cases h0 : h.val = 0
        · rw [h0]; simp [Nat.mod_eq_of_lt (Nat.mod_lt _ hm0)]
        · have hmod : (m - h.val % m) % m = m - h.val := by
            rw [Nat.mod_eq_of_lt h.isLt, Nat.mod_eq_of_lt (by have := h.isLt; omega)]
          rw [hmod]; congr 1; have := h.isLt; omega
      apply hA (true, g) (false, h') hh' h1
      · rw [hstep1]; exact h2
      · rw [hstep2]; exact h3
  · rintro ⟨hRot, hRefl⟩ ⟨sg, rg⟩ ⟨sh, rh⟩ hh h1 h2 h3
    cases sh with
    | true =>
      exfalso; apply hh; apply Prod.ext; rfl; apply Fin.ext; dsimp only [D, dihedralGroup]
      have hsub : rh.val + m - rh.val = m := by omega
      rw [hsub, Nat.mod_self]
    | false =>
      have hrh : Z.mul rh rh ≠ Z.one := fun heq => hh (Prod.ext rfl heq)
      cases sg with
      | false => exact hRot rg rh hrh h1 h2 h3
      | true =>
        let rh' := Z.inv rh
        have hrh' : Z.mul rh' rh' ≠ Z.one := by
          intro h2'; apply hrh
          have : Z.mul (Z.mul rh rh) (Z.mul rh' rh') = Z.one := by
            rw [Z.mul_assoc, ← Z.mul_assoc rh rh' rh', Z.mul_right_inv, Z.one_mul, Z.mul_right_inv]
          rw [h2', Z.mul_one] at this; exact this
        have hs1 : D.mul (true, rg) (false, rh) = (true, Z.mul rg rh') := by
          apply Prod.ext; rfl; apply Fin.ext; dsimp only [D, dihedralGroup, Z, zmGroup, rh']
          rw [Nat.add_mod_mod, Nat.mod_eq_of_lt rh.isLt]; congr 1; have := rh.isLt; omega
        have hs2 : D.mul (D.mul (true, rg) (false, rh)) (false, rh) = (true, Z.mul (Z.mul rg rh') rh') := by
          rw [hs1]; apply Prod.ext; rfl; apply Fin.ext; dsimp only [D, dihedralGroup, Z, zmGroup, rh']
          have hle : rh.val ≤ m := Nat.le_of_lt rh.isLt
          have h2 : (Z.mul rg rh').val + m - rh.val = (Z.mul rg rh').val + (m - rh.val) := by omega
          change ((Z.mul rg rh').val + m - rh.val) % m = ((Z.mul rg rh').val + (m - rh.val % m) % m) % m
          rw [h2, Nat.add_mod_mod, Nat.mod_eq_of_lt rh.isLt]
        rw [hs1] at h2; rw [hs2] at h3
        exact hRefl rg rh' hrh' h1 h2 h3

/-- **THEOREM P2.3A (UNCONDITIONAL ALL-ODD-`m` EXACT DIHEDRAL EQUATIONAL THEOREM + UNIQUE EXTREMIZER):**
    For EVERY odd `m ≥ 3`, `r_3^{eq,dist}(D_{2m}) = m + 1` with UNIQUE extremizer `R ∪ {e}`! -/
theorem dihedral_odd_eq3ap_exact_all_m (m : Nat) (hm : 3 ≤ m) (hodd : m % 2 = 1) :
    let hm0 : 0 < m := by omega
    let D := dihedralGroup m hm0
    let extSet : Bool × Fin m → Bool := fun x => x.1 || (x.2.val == 0)
    (countBoolFin extSet = m + 1 ∧ Eq3APFreeDistinct D (fun x => extSet x = true)) ∧
    (∀ A : Bool × Fin m → Bool, Eq3APFreeDistinct D (fun x => A x = true) →
      countBoolFin A ≤ m + 1 ∧
      (countBoolFin A = m + 1 → ∀ x, A x = extSet x)) := by
  have hm0 : 0 < m := by omega
  intro hm0' D extSet
  have hcnt_ext : countBoolFin extSet = m + 1 := by
    unfold countBoolFin
    have hR : countFin (fun i : Fin m => extSet (true, i)) = m := (countFin_eq_n_iff _).mpr (fun _ => rfl)
    have hT : countFin (fun i : Fin m => extSet (false, i)) = 1 := by
      unfold countFin
      have hsub1 : ∀ x ∈ (List.finRange m).filter (fun i : Fin m => extSet (false, i)), x ∈ [⟨0, hm0⟩] := by
        intro x hx; have hc := (List.mem_filter.mp hx).2
        simp only [extSet, Bool.false_or, beq_iff_eq] at hc
        have hx0 : x = ⟨0, hm0⟩ := Fin.ext hc
        simp [hx0]
      have hsub2 : ∀ x ∈ ([⟨0, hm0⟩] : List (Fin m)), x ∈ (List.finRange m).filter (fun i => extSet (false, i)) := by
        intro x hx; simp only [List.mem_singleton] at hx; subst hx
        exact List.mem_filter.mpr ⟨List.mem_finRange _, by simp [extSet]⟩
      have h1 := list_nodup_len_le (list_nodup_filter _ (List.nodup_finRange m)) hsub1
      have h2 := list_nodup_len_le (by simp : ([⟨0, hm0⟩] : List (Fin m)).Nodup) hsub2
      simp only [List.length_cons, List.length_nil] at h1 h2; omega
    omega
  have hfree_ext : Eq3APFreeDistinct D (fun x => extSet x = true) := by
    intro x y z _ hxz _ heq hAx hAy _
    have hinv_eq : ∀ u, extSet u = true → D.inv u = u ∧ D.mul u u = D.one := by
      rintro ⟨su, ru⟩ hu
      cases su with
      | false =>
        simp only [extSet, Bool.false_or, beq_iff_eq] at hu
        have hru : ru = ⟨0, hm0⟩ := Fin.ext hu; subst hru
        exact ⟨Prod.ext rfl (Fin.ext (by dsimp only [D, dihedralGroup]; simp)),
               Prod.ext rfl (Fin.ext (by dsimp only [D, dihedralGroup]; simp))⟩
      | true =>
        exact ⟨rfl, Prod.ext rfl (Fin.ext (by
          dsimp only [D, dihedralGroup]
          have hsub : ru.val + m - ru.val = m := by omega
          rw [hsub, Nat.mod_self]))⟩
    have ⟨hinvx, _⟩ := hinv_eq x hAx
    have ⟨_, hy2⟩ := hinv_eq y hAy
    rw [hy2] at heq
    have hz : z = D.inv x := D.mul_left_cancel (by rw [heq, D.mul_right_inv])
    rw [hinvx] at hz; exact hxz hz.symm
  refine ⟨⟨hcnt_ext, hfree_ext⟩, fun A hA => ?_⟩
  by_cases hex_rot : ∃ c : Fin m, c.val ≠ 0 ∧ A (false, c) = true
  · rcases hex_rot with ⟨c, hc0, hAc⟩
    let Z := zmGroup m hm0
    let d : Fin m := Z.mul c c
    have hd0 : d.val ≠ 0 := by
      dsimp only [d, Z, zmGroup]; have hc := c.isLt
      rw [nat_mod_cases_lt2 (by omega)]; split <;> omega
    let fR : Fin m → Fin m := fun i => Z.mul i (Z.inv d)
    have hfR_inj : ∀ i1 i2, fR i1 = fR i2 → i1 = i2 := fun _ _ h => Z.mul_right_cancel h
    have hfR_disj : ∀ i : Fin m, A (true, i) = true → A (true, fR i) = false := by
      intro i hAi
      have hne_ij : i ≠ fR i := by
        intro heq
        have h1 : Z.mul i Z.one = Z.mul i (Z.inv d) := by rw [Z.mul_one]; exact heq
        have h2 := Z.mul_left_cancel h1
        have h3 : d = Z.one := by rw [← Z.inv_inv d, ← h2]; apply Fin.ext; dsimp only [Z, zmGroup]; simp
        exact hd0 (congrArg Fin.val h3)
      have hmul : D.mul (true, i) (true, fR i) = D.mul (false, c) (false, c) := by
        apply Prod.ext; rfl; apply Fin.ext; dsimp only [D, dihedralGroup, fR, Z, zmGroup]
        have hi := i.isLt; have hd := d.isLt
        have hinv_val : (m - d.val % m) % m = m - d.val := by rw [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt (by omega)]
        rw [hinv_val]
        by_cases hle : d.val ≤ i.val
        · have hmod : (i.val + (m - d.val)) % m = i.val - d.val := by
            have : i.val + (m - d.val) = (i.val - d.val) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          have : i.val + m - (i.val - d.val) = d.val + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hd]; rfl
        · have hmod : (i.val + (m - d.val)) % m = i.val + m - d.val := by
            rw [show i.val + (m - d.val) = i.val + m - d.val by omega]; exact Nat.mod_eq_of_lt (by omega)
          rw [hmod]; have : i.val + m - (i.val + m - d.val) = d.val := by omega
          rw [this, Nat.mod_eq_of_lt hd]; rfl
      exact Classical.byContradiction fun hneF => by
        have hT : A (true, fR i) = true := by cases h : A (true, fR i) <;> simp_all
        exact hA (true, i) (false, c) (true, fR i)
          (by intro h; cases h) (fun h => hne_ij (congrArg Prod.snd h)) (by intro h; cases h)
          hmul hAi hAc hT
    have hR_le : 2 * countFin (fun i => A (true, i)) ≤ m :=
      countFin_le_half_of_inj_disjoint (fun i => A (true, i)) fR hfR_inj hfR_disj
    let fT : Fin m → Fin m := fun i => Z.mul d (Z.inv i)
    have hfT_inj : ∀ i1 i2, fT i1 = fT i2 → i1 = i2 := fun _ _ h => Z.inv_inj (Z.mul_left_cancel h)
    have hfT_disj : ∀ i : Fin m, i ≠ c → A (false, i) = true → A (false, fT i) = false := by
      intro i hic hAi
      have hmul : D.mul (false, i) (false, fT i) = D.mul (false, c) (false, c) := by
        apply Prod.ext; rfl; change Z.mul i (Z.mul (Z.mul c c) (Z.inv i)) = Z.mul c c
        rw [zmGroup_comm m hm0 i, Z.mul_assoc, Z.mul_left_inv, Z.mul_one]
      have hmulZ : Z.mul i (fT i) = Z.mul c c := congrArg Prod.snd hmul
      have hne_fc : fT i ≠ c := fun h => by
        have h1 := hmulZ; rw [h] at h1
        exact hic (Z.mul_right_cancel h1)
      have hne_fi : fT i ≠ i := fun h => by
        have h1 := hmulZ; rw [h] at h1
        have hv := congrArg Fin.val h1; dsimp only [Z, zmGroup] at hv
        have h2i : i.val + i.val = 2 * i.val := by omega
        have h2c : c.val + c.val = 2 * c.val := by omega
        rw [h2i, h2c] at hv
        exact hic (zm_double_inj hodd hv)
      exact Classical.byContradiction fun hneF => by
        have hT : A (false, fT i) = true := by cases h : A (false, fT i) <;> simp_all
        exact hA (false, i) (false, c) (false, fT i)
          (fun h => hic (congrArg Prod.snd h))
          (fun h => hne_fi (congrArg Prod.snd h).symm)
          (fun h => hne_fc (congrArg Prod.snd h).symm)
          hmul hAi hAc hT
    have hT_le : 2 * countFin (fun i => A (false, i)) ≤ m + 1 :=
      (countFin_le_half_plus_one_of_one_fixed (fun i => A (false, i)) c hAc fT hfT_inj hfT_disj).1
    unfold countBoolFin; exact ⟨by omega, fun heq => by omega⟩
  · have hrot0 : ∀ i : Fin m, i.val ≠ 0 → A (false, i) = false := fun i hi =>
      Classical.byContradiction fun hne => hex_rot ⟨i, hi, by cases h : A (false, i) <;> simp_all⟩
    have hT_le1 : countFin (fun i : Fin m => A (false, i)) ≤ 1 := by
      have hsub : ∀ i ∈ (List.finRange m).filter (fun i => A (false, i)), i ∈ [⟨0, hm0⟩] := by
        intro i hi
        by_cases h0 : i.val = 0
        · have hi0 : i = ⟨0, hm0⟩ := Fin.ext h0; simp [hi0]
        · have := hrot0 i h0; rw [(List.mem_filter.mp hi).2] at this; exact Bool.noConfusion this
      exact list_nodup_len_le (list_nodup_filter _ (List.nodup_finRange m)) hsub
    have hR_lem : countFin (fun i : Fin m => A (true, i)) ≤ m := countFin_le _
    unfold countBoolFin
    refine ⟨by omega, fun heq => ?_⟩
    have hallR : ∀ i : Fin m, A (true, i) = true := (countFin_eq_n_iff _).mp (by omega)
    have hA0 : A (false, ⟨0, hm0⟩) = true := by
      obtain ⟨i, hi⟩ := countFin_pos_exists (fun i => A (false, i)) (by omega)
      by_cases h0 : i.val = 0
      · have : i = ⟨0, hm0⟩ := Fin.ext h0; rw [← this]; exact hi
      · exfalso; rw [hrot0 i h0] at hi; exact Bool.noConfusion hi
    rintro ⟨sx, rx⟩
    cases sx with
    | true => simp [extSet, hallR rx]
    | false =>
      by_cases h0 : rx.val = 0
      · have hrx : rx = ⟨0, hm0⟩ := Fin.ext h0; subst hrx; simp [extSet, hA0]
      · simp [extSet, h0, hrot0 rx h0]

/-- **THEOREM P2.3B (UNCONDITIONAL ALL-EVEN-`m` EXACT DIHEDRAL EQUATIONAL THEOREM + UNIQUE EXTREMIZER):**
    For EVERY even `m ≥ 4`, `r_3^{eq,dist}(D_{2m}) = m + 2` with UNIQUE extremizer `R ∪ {e, r^{m/2}}`! -/
theorem dihedral_even_eq3ap_exact_all_m (m : Nat) (hm : 4 ≤ m) (heven : m % 2 = 0) :
    let hm0 : 0 < m := by omega
    let D := dihedralGroup m hm0
    let extSet : Bool × Fin m → Bool := fun x => x.1 || (x.2.val == 0) || (x.2.val == m / 2)
    (countBoolFin extSet = m + 2 ∧ Eq3APFreeDistinct D (fun x => extSet x = true)) ∧
    (∀ A : Bool × Fin m → Bool, Eq3APFreeDistinct D (fun x => A x = true) →
      countBoolFin A ≤ m + 2 ∧
      (countBoolFin A = m + 2 → ∀ x, A x = extSet x)) := by
  have hm0 : 0 < m := by omega
  intro hm0' D extSet
  let half : Fin m := ⟨m / 2, by omega⟩
  let zero : Fin m := ⟨0, hm0⟩
  have hcnt_ext : countBoolFin extSet = m + 2 := by
    unfold countBoolFin
    have hR : countFin (fun i : Fin m => extSet (true, i)) = m := (countFin_eq_n_iff _).mpr (fun _ => rfl)
    have hT : countFin (fun i : Fin m => extSet (false, i)) = 2 := by
      unfold countFin
      have hsub1 : ∀ x ∈ (List.finRange m).filter (fun i => extSet (false, i)), x ∈ [zero, half] := by
        intro x hx; have hc := (List.mem_filter.mp hx).2
        simp only [extSet, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hc
        rcases hc with h0 | h1
        · have hx0 : x = zero := Fin.ext h0; simp [hx0]
        · have hx1 : x = half := Fin.ext h1; simp [hx1]
      have hsub2 : ∀ x ∈ ([zero, half] : List (Fin m)), x ∈ (List.finRange m).filter (fun i => extSet (false, i)) := by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact List.mem_filter.mpr ⟨List.mem_finRange _, by simp [extSet, zero]⟩
        · exact List.mem_filter.mpr ⟨List.mem_finRange _, by simp [extSet, half]⟩
      have hnd2 : ([zero, half] : List (Fin m)).Nodup := by
        rw [List.nodup_cons, List.nodup_cons]
        refine ⟨?_, by simp, List.nodup_nil⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        intro h; have := congrArg Fin.val h; dsimp only [zero, half] at this; omega
      have h1 := list_nodup_len_le (list_nodup_filter _ (List.nodup_finRange m)) hsub1
      have h2 := list_nodup_len_le hnd2 hsub2
      simp only [List.length_cons, List.length_nil] at h1 h2; omega
    omega
  have hfree_ext : Eq3APFreeDistinct D (fun x => extSet x = true) := by
    intro x y z _ hxz _ heq hAx hAy _
    have hinv_eq : ∀ u, extSet u = true → D.inv u = u ∧ D.mul u u = D.one := by
      rintro ⟨su, ru⟩ hu
      cases su with
      | false =>
        simp only [extSet, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hu
        rcases hu with h0 | h1
        · have hru : ru = zero := Fin.ext h0; subst hru
          exact ⟨Prod.ext rfl (Fin.ext (by dsimp only [D, dihedralGroup, zero]; simp)),
                 Prod.ext rfl (Fin.ext (by dsimp only [D, dihedralGroup, zero]; simp))⟩
        · have hru : ru = half := Fin.ext h1; subst hru
          exact ⟨Prod.ext rfl (Fin.ext (by
            dsimp only [D, dihedralGroup, half]
            have hsub : m - m / 2 = m / 2 := by omega
            rw [hsub, Nat.mod_eq_of_lt (by omega)])),
                 Prod.ext rfl (Fin.ext (by
            dsimp only [D, dihedralGroup, half]
            have hsum : m / 2 + m / 2 = m := by omega
            rw [hsum, Nat.mod_self]))⟩
      | true =>
        exact ⟨rfl, Prod.ext rfl (Fin.ext (by
          dsimp only [D, dihedralGroup]
          have hsub : ru.val + m - ru.val = m := by omega
          rw [hsub, Nat.mod_self]))⟩
    have ⟨hinvx, _⟩ := hinv_eq x hAx
    have ⟨_, hy2⟩ := hinv_eq y hAy
    rw [hy2] at heq
    have hz : z = D.inv x := D.mul_left_cancel (by rw [heq, D.mul_right_inv])
    rw [hinvx] at hz; exact hxz hz.symm
  refine ⟨⟨hcnt_ext, hfree_ext⟩, fun A hA => ?_⟩
  by_cases hex_rot : ∃ c : Fin m, c.val ≠ 0 ∧ c.val ≠ m / 2 ∧ A (false, c) = true
  · rcases hex_rot with ⟨c, hc0, hch, hAc⟩
    let Z := zmGroup m hm0
    let d : Fin m := Z.mul c c
    have hd0 : d.val ≠ 0 := by
      dsimp only [d, Z, zmGroup]; have hc := c.isLt
      rw [nat_mod_cases_lt2 (by omega)]; split <;> omega
    let fR : Fin m → Fin m := fun i => Z.mul i (Z.inv d)
    have hfR_inj : ∀ i1 i2, fR i1 = fR i2 → i1 = i2 := fun _ _ h => Z.mul_right_cancel h
    have hfR_disj : ∀ i : Fin m, A (true, i) = true → A (true, fR i) = false := by
      intro i hAi
      have hne_ij : i ≠ fR i := by
        intro heq
        have h1 : Z.mul i Z.one = Z.mul i (Z.inv d) := by rw [Z.mul_one]; exact heq
        have h2 := Z.mul_left_cancel h1
        have h3 : d = Z.one := by rw [← Z.inv_inv d, ← h2]; apply Fin.ext; dsimp only [Z, zmGroup]; simp
        exact hd0 (congrArg Fin.val h3)
      have hmul : D.mul (true, i) (true, fR i) = D.mul (false, c) (false, c) := by
        apply Prod.ext; rfl; apply Fin.ext; dsimp only [D, dihedralGroup, fR, Z, zmGroup]
        have hi := i.isLt; have hd := d.isLt
        have hinv_val : (m - d.val % m) % m = m - d.val := by rw [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt (by omega)]
        rw [hinv_val]
        by_cases hle : d.val ≤ i.val
        · have hmod : (i.val + (m - d.val)) % m = i.val - d.val := by
            have : i.val + (m - d.val) = (i.val - d.val) + m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          have : i.val + m - (i.val - d.val) = d.val + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hd]; rfl
        · have hmod : (i.val + (m - d.val)) % m = i.val + m - d.val := by
            rw [show i.val + (m - d.val) = i.val + m - d.val by omega]; exact Nat.mod_eq_of_lt (by omega)
          rw [hmod]; have : i.val + m - (i.val + m - d.val) = d.val := by omega
          rw [this, Nat.mod_eq_of_lt hd]; rfl
      exact Classical.byContradiction fun hneF => by
        have hT : A (true, fR i) = true := by cases h : A (true, fR i) <;> simp_all
        exact hA (true, i) (false, c) (true, fR i)
          (by intro h; cases h) (fun h => hne_ij (congrArg Prod.snd h)) (by intro h; cases h)
          hmul hAi hAc hT
    have hR_le : 2 * countFin (fun i => A (true, i)) ≤ m :=
      countFin_le_half_of_inj_disjoint (fun i => A (true, i)) fR hfR_inj hfR_disj
    let c2 : Fin m := ⟨(c.val + m / 2) % m, Nat.mod_lt _ hm0⟩
    let fT : Fin m → Fin m := fun i => Z.mul d (Z.inv i)
    have hfT_inj : ∀ i1 i2, fT i1 = fT i2 → i1 = i2 := fun _ _ h => Z.inv_inj (Z.mul_left_cancel h)
    have hfT_disj : ∀ i : Fin m, i ≠ c → i ≠ c2 → A (false, i) = true → A (false, fT i) = false := by
      intro i hic hic2 hAi
      have hmul : D.mul (false, i) (false, fT i) = D.mul (false, c) (false, c) := by
        apply Prod.ext; rfl; change Z.mul i (Z.mul (Z.mul c c) (Z.inv i)) = Z.mul c c
        rw [zmGroup_comm m hm0 i, Z.mul_assoc, Z.mul_left_inv, Z.mul_one]
      have hmulZ : Z.mul i (fT i) = Z.mul c c := congrArg Prod.snd hmul
      have hne_fc : fT i ≠ c := fun h => by
        have h1 := hmulZ; rw [h] at h1
        exact hic (Z.mul_right_cancel h1)
      have hne_fi : fT i ≠ i := fun h => by
        have h1 := hmulZ; rw [h] at h1
        have hv := congrArg Fin.val h1; dsimp only [Z, zmGroup] at hv
        have hi := i.isLt; have hc := c.isLt
        have hval : i.val = c.val ∨ i.val = (c.val + m / 2) % m := by
          rw [nat_mod_cases_lt2 (by omega), nat_mod_cases_lt2 (by omega)] at hv
          rw [nat_mod_cases_lt2 (by omega)]
          split at hv <;> split at hv <;> split <;> omega
        rcases hval with h1' | h2'
        · exact hic (Fin.ext h1')
        · exact hic2 (Fin.ext h2')
      exact Classical.byContradiction fun hneF => by
        have hT : A (false, fT i) = true := by cases h : A (false, fT i) <;> simp_all
        exact hA (false, i) (false, c) (false, fT i)
          (fun h => hic (congrArg Prod.snd h))
          (fun h => hne_fi (congrArg Prod.snd h).symm)
          (fun h => hne_fc (congrArg Prod.snd h).symm)
          hmul hAi hAc hT
    have hT_le : 2 * countFin (fun i => A (false, i)) ≤ m + 2 :=
      countFin_le_half_plus_two_of_two_fixed (fun i => A (false, i)) c c2 fT hfT_inj hfT_disj
    unfold countBoolFin; exact ⟨by omega, fun heq => by omega⟩
  · have hrot0 : ∀ i : Fin m, i.val ≠ 0 → i.val ≠ m / 2 → A (false, i) = false := fun i h0 hh =>
      Classical.byContradiction fun hne => hex_rot ⟨i, h0, hh, by cases h : A (false, i) <;> simp_all⟩
    have hT_le2 : countFin (fun i : Fin m => A (false, i)) ≤ 2 := by
      have hsub : ∀ i ∈ (List.finRange m).filter (fun i => A (false, i)), i ∈ [zero, half] := by
        intro i hi
        by_cases h0 : i.val = 0
        · have hi0 : i = zero := Fin.ext h0; simp [hi0]
        · by_cases hh : i.val = m / 2
          · have hih : i = half := Fin.ext hh; simp [hih]
          · exfalso; have := hrot0 i h0 hh; rw [(List.mem_filter.mp hi).2] at this; exact Bool.noConfusion this
      exact list_nodup_len_le (list_nodup_filter _ (List.nodup_finRange m)) hsub
    have hR_lem : countFin (fun i : Fin m => A (true, i)) ≤ m := countFin_le _
    unfold countBoolFin
    refine ⟨by omega, fun heq => ?_⟩
    have hallR : ∀ i : Fin m, A (true, i) = true := (countFin_eq_n_iff _).mp (by omega)
    have hTeq : countFin (fun i : Fin m => A (false, i)) = 2 := by omega
    have hA0 : A (false, zero) = true := Classical.byContradiction fun hne => by
      have hF : A (false, zero) = false := by cases h : A (false, zero) <;> simp_all
      have hsub : ∀ i ∈ (List.finRange m).filter (fun i => A (false, i)), i ∈ [half] := by
        intro i hi
        by_cases h0 : i.val = 0
        · exfalso; have hiz : i = zero := Fin.ext h0
          have hiT := (List.mem_filter.mp hi).2; rw [hiz, hF] at hiT; exact Bool.noConfusion hiT
        · by_cases hh : i.val = m / 2
          · have hih : i = half := Fin.ext hh; simp [hih]
          · exfalso; have := hrot0 i h0 hh; rw [(List.mem_filter.mp hi).2] at this; exact Bool.noConfusion this
      have h1 := list_nodup_len_le (list_nodup_filter _ (List.nodup_finRange m)) hsub
      simp only [List.length_cons, List.length_nil] at h1; unfold countFin at hTeq; omega
    have hAh : A (false, half) = true := Classical.byContradiction fun hne => by
      have hF : A (false, half) = false := by cases h : A (false, half) <;> simp_all
      have hsub : ∀ i ∈ (List.finRange m).filter (fun i => A (false, i)), i ∈ [zero] := by
        intro i hi
        by_cases h0 : i.val = 0
        · have hi0 : i = zero := Fin.ext h0; simp [hi0]
        · by_cases hh : i.val = m / 2
          · exfalso; have hih : i = half := Fin.ext hh
            have hiT := (List.mem_filter.mp hi).2; rw [hih, hF] at hiT; exact Bool.noConfusion hiT
          · exfalso; have := hrot0 i h0 hh; rw [(List.mem_filter.mp hi).2] at this; exact Bool.noConfusion this
      have h1 := list_nodup_len_le (list_nodup_filter _ (List.nodup_finRange m)) hsub
      simp only [List.length_cons, List.length_nil] at h1; unfold countFin at hTeq; omega
    rintro ⟨sx, rx⟩
    cases sx with
    | true => simp [extSet, hallR rx]
    | false =>
      by_cases h0 : rx.val = 0
      · have hrx : rx = zero := Fin.ext h0; subst hrx; simp [extSet, zero, hA0]
      · by_cases hh : rx.val = m / 2
        · have hrx : rx = half := Fin.ext hh; subst hrx; simp [extSet, half, hAh]
        · rw [hrot0 rx h0 hh]
          have hne0 : (rx.val == 0) = false := beq_false_of_ne h0
          have hneh : (rx.val == m / 2) = false := beq_false_of_ne hh
          simp [extSet, hne0, hneh]

/-- Dicyclic group `Dic_{4m}` (order `4m`, `m ≥ 2`) on `Bool × Fin (2*m)`. -/
def dicyclicGroup (m : Nat) (hm : 2 ≤ m) : FinGroup (Bool × Fin (2 * m)) where
  mul u v :=
    match u.1, v.1 with
    | false, _     => (v.1, ⟨(u.2.val + v.2.val) % (2 * m), Nat.mod_lt _ (by omega)⟩)
    | true,  false => (true, ⟨(u.2.val + 2 * m - v.2.val) % (2 * m), Nat.mod_lt _ (by omega)⟩)
    | true,  true  => (false, ⟨(u.2.val + 2 * m - v.2.val + m) % (2 * m), Nat.mod_lt _ (by omega)⟩)
  one := (false, ⟨0, by omega⟩)
  inv u :=
    match u.1 with
    | false => (false, ⟨(2 * m - u.2.val) % (2 * m), Nat.mod_lt _ (by omega)⟩)
    | true  => (true, ⟨(u.2.val + m) % (2 * m), Nat.mod_lt _ (by omega)⟩)
  mul_assoc a b c := by
    rcases a with ⟨sa, ra⟩; rcases b with ⟨sb, rb⟩; rcases c with ⟨sc, rc⟩
    have hra := ra.isLt; have hrb := rb.isLt; have hrc := rc.isLt
    cases sa <;> cases sb <;> cases sc <;> apply Prod.ext <;> try rfl
    all_goals apply Fin.ext; dsimp only
    · rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    · rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    · have h1 : ((ra.val + rb.val) % (2 * m) + 2 * m - rc.val) % (2 * m) =
          (ra.val + rb.val + (2 * m - rc.val)) % (2 * m) := by
        have hs : (ra.val + rb.val) % (2 * m) + 2 * m - rc.val = (ra.val + rb.val) % (2 * m) + (2 * m - rc.val) := by omega
        rw [hs, Nat.mod_add_mod]
      rw [h1, Nat.add_mod_mod]; congr 1; omega
    · have h1 : ((ra.val + rb.val) % (2 * m) + 2 * m - rc.val + m) % (2 * m) =
          (ra.val + rb.val + (2 * m - rc.val + m)) % (2 * m) := by
        have hs : (ra.val + rb.val) % (2 * m) + 2 * m - rc.val + m = (ra.val + rb.val) % (2 * m) + (2 * m - rc.val + m) := by omega
        rw [hs, Nat.mod_add_mod]
      rw [h1, Nat.add_mod_mod]; congr 1; omega
    · have h1 : ((ra.val + 2 * m - rb.val) % (2 * m) + 2 * m - rc.val) % (2 * m) =
          (ra.val + (2 * m - rb.val) + (2 * m - rc.val)) % (2 * m) := by
        have hs1 : (ra.val + 2 * m - rb.val) % (2 * m) + 2 * m - rc.val = (ra.val + 2 * m - rb.val) % (2 * m) + (2 * m - rc.val) := by omega
        have hs2 : ra.val + 2 * m - rb.val = ra.val + (2 * m - rb.val) := by omega
        rw [hs1, hs2, Nat.mod_add_mod]
      rw [h1]
      by_cases hsum : rb.val + rc.val < 2 * m
      · rw [Nat.mod_eq_of_lt hsum]
        have : ra.val + (2 * m - rb.val) + (2 * m - rc.val) = (ra.val + 2 * m - (rb.val + rc.val)) + 2 * m := by omega
        rw [this, Nat.add_mod_right]
      · have hmod : (rb.val + rc.val) % (2 * m) = rb.val + rc.val - 2 * m := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; congr 1; omega
    · have h1 : ((ra.val + 2 * m - rb.val) % (2 * m) + 2 * m - rc.val + m) % (2 * m) =
          (ra.val + (2 * m - rb.val) + (2 * m - rc.val + m)) % (2 * m) := by
        have hs1 : (ra.val + 2 * m - rb.val) % (2 * m) + 2 * m - rc.val + m = (ra.val + 2 * m - rb.val) % (2 * m) + (2 * m - rc.val + m) := by omega
        have hs2 : ra.val + 2 * m - rb.val = ra.val + (2 * m - rb.val) := by omega
        rw [hs1, hs2, Nat.mod_add_mod]
      rw [h1]
      by_cases hsum : rb.val + rc.val < 2 * m
      · rw [Nat.mod_eq_of_lt hsum]
        have : ra.val + (2 * m - rb.val) + (2 * m - rc.val + m) = (ra.val + 2 * m - (rb.val + rc.val) + m) + 2 * m := by omega
        rw [this, Nat.add_mod_right]
      · have hmod : (rb.val + rc.val) % (2 * m) = rb.val + rc.val - 2 * m := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; congr 1; omega
    · have h1 : ((ra.val + 2 * m - rb.val + m) % (2 * m) + rc.val) % (2 * m) =
          (ra.val + (2 * m - rb.val) + m + rc.val) % (2 * m) := by
        have hs : ra.val + 2 * m - rb.val + m = ra.val + (2 * m - rb.val) + m := by omega
        rw [hs, Nat.mod_add_mod]
      rw [h1]
      by_cases hle : rc.val ≤ rb.val
      · have hmod : (rb.val + 2 * m - rc.val) % (2 * m) = rb.val - rc.val := by
          have : rb.val + 2 * m - rc.val = (rb.val - rc.val) + 2 * m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; congr 1; omega
      · have hmod : (rb.val + 2 * m - rc.val) % (2 * m) = rb.val + 2 * m - rc.val := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have : ra.val + (2 * m - rb.val) + m + rc.val = (ra.val + 2 * m - (rb.val + 2 * m - rc.val) + m) + 2 * m := by omega
        rw [this, Nat.add_mod_right]
    · have h1 : ((ra.val + 2 * m - rb.val + m) % (2 * m) + rc.val) % (2 * m) =
          (ra.val + (2 * m - rb.val) + m + rc.val) % (2 * m) := by
        have hs : ra.val + 2 * m - rb.val + m = ra.val + (2 * m - rb.val) + m := by omega
        rw [hs, Nat.mod_add_mod]
      rw [h1]
      have hmod_cases : (rb.val + 2 * m - rc.val + m) % (2 * m) =
          if rb.val + m < rc.val then rb.val + 3 * m - rc.val
          else if rb.val < rc.val + m then rb.val + m - rc.val
          else rb.val - rc.val - m := by
        by_cases c1 : rb.val + m < rc.val
        · simp only [c1, ↓reduceIte]
          rw [show rb.val + 2 * m - rc.val + m = rb.val + 3 * m - rc.val by omega]
          exact Nat.mod_eq_of_lt (by omega)
        · by_cases c2 : rb.val < rc.val + m
          · simp only [c1, c2, ↓reduceIte]
            have : rb.val + 2 * m - rc.val + m = (rb.val + m - rc.val) + 2 * m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · simp only [c1, c2, ↓reduceIte]
            have : rb.val + 2 * m - rc.val + m = (rb.val - rc.val - m) + 2 * (2 * m) := by omega
            rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod_cases]
      split
      · have : ra.val + (2 * m - rb.val) + m + rc.val = (ra.val + 2 * m - (rb.val + 3 * m - rc.val)) + 2 * (2 * m) := by omega
        rw [this, Nat.add_mul_mod_self_right]
      · split
        · have : ra.val + (2 * m - rb.val) + m + rc.val = (ra.val + 2 * m - (rb.val + m - rc.val)) + 2 * m := by omega
          rw [this, Nat.add_mod_right]
        · congr 1; omega
  mul_one a := by
    rcases a with ⟨sa, ra⟩; cases sa <;> apply Prod.ext <;> try rfl
    · apply Fin.ext; dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt ra.isLt]
    · apply Fin.ext; dsimp only; rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt ra.isLt]
  one_mul a := by
    rcases a with ⟨sa, ra⟩; cases sa <;> apply Prod.ext <;> try rfl
    · apply Fin.ext; dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt ra.isLt]
    · apply Fin.ext; dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt ra.isLt]
  mul_left_inv a := by
    rcases a with ⟨sa, ra⟩; have hra := ra.isLt
    cases sa <;> apply Prod.ext <;> try rfl
    · apply Fin.ext; dsimp only
      rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt hra), Nat.mod_self]
    · apply Fin.ext; dsimp only
      have hs : (ra.val + m) % (2 * m) + 2 * m - ra.val + m = (ra.val + m) % (2 * m) + (2 * m - ra.val + m) := by omega
      rw [hs, Nat.mod_add_mod]
      have : ra.val + m + (2 * m - ra.val + m) = 2 * (2 * m) := by omega
      rw [this, Nat.mul_mod_left]

def NoAntipodal {m : Nat} (A : Fin (2 * m) → Bool) : Prop :=
  ∀ i : Fin (2 * m), A i = true → A ⟨(i.val + m) % (2 * m), Nat.mod_lt _ (by have := i.isLt; omega)⟩ = false

/-- **THEOREM P2.4 (UNCONDITIONAL ALL-`m` EXACT DICYCLIC PROGRESSION STRUCTURE LAW):**
    `r_3^{prog}(Dic_{4m}) = max(r_3(ℤ_{2m}), 2 · r_3^{no-antipodal}(ℤ_{2m}))` FOR ALL `m ≥ 2`! -/
theorem dicyclic_prog3ap_exact_all_m (m : Nat) (hm : 2 ≤ m) (A : Bool × Fin (2 * m) → Bool) :
    Prog3APFree (dicyclicGroup m hm) (fun x => A x = true) ↔
    Prog3APFree (zmGroup (2 * m) (by omega)) (fun i => A (false, i) = true) ∧
    Prog3APFree (zmGroup (2 * m) (by omega)) (fun i => A (true, i) = true) ∧
    ((∃ j, A (true, j) = true) → NoAntipodal (fun i => A (false, i))) ∧
    ((∃ i, A (false, i) = true) → NoAntipodal (fun j => A (true, j))) := by
  have hm2 : 0 < 2 * m := by omega
  let G := dicyclicGroup m hm
  let Z := zmGroup (2 * m) hm2
  have hsq_true : ∀ r : Fin (2 * m), G.mul (true, r) (true, r) = (false, ⟨m, by omega⟩) := by
    intro r; apply Prod.ext; rfl; apply Fin.ext; dsimp only [G, dicyclicGroup]
    have : r.val + 2 * m - r.val + m = m + 2 * m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hsq_ne1 : ∀ r : Fin (2 * m), G.mul (true, r) (true, r) ≠ G.one := by
    intro r heq; rw [hsq_true r] at heq
    have := congrArg (fun p => p.2.val) heq; dsimp only [G, dicyclicGroup] at this; omega
  have hstep_antip : ∀ (s : Bool) (i r : Fin (2 * m)),
      G.mul (G.mul (s, i) (true, r)) (true, r) = (s, ⟨(i.val + m) % (2 * m), Nat.mod_lt _ hm2⟩) := by
    intro s i r; rw [G.mul_assoc, hsq_true r]
    cases s with
    | false => rfl
    | true =>
      apply Prod.ext; rfl; apply Fin.ext; dsimp only [G, dicyclicGroup]
      have hsub : i.val + 2 * m - m = i.val + m := by omega
      rw [hsub]
  constructor
  · intro hA
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g h hh h1 h2 h3
      exact hA (false, g) (false, h) (fun he => hh (congrArg Prod.snd he)) h1 h2 h3
    · intro g h hh h1 h2 h3
      let h' := Z.inv h
      have hh' : G.mul (false, h') (false, h') ≠ G.one := by
        intro he; have h2' : Z.mul h' h' = Z.one := congrArg Prod.snd he
        apply hh
        have : Z.mul (Z.mul h h) (Z.mul h' h') = Z.one := by
          rw [Z.mul_assoc, ← Z.mul_assoc h h' h', Z.mul_right_inv, Z.one_mul, Z.mul_right_inv]
        rw [h2', Z.mul_one] at this; exact this
      have hs1 : G.mul (true, g) (false, h') = (true, Z.mul g h) := by
        apply Prod.ext; rfl; apply Fin.ext; dsimp only [G, dicyclicGroup, Z, zmGroup, h']
        by_cases h0 : h.val = 0
        · rw [h0]; simp [Nat.mod_eq_of_lt g.isLt]
        · have hmod : (2 * m - h.val % (2 * m)) % (2 * m) = 2 * m - h.val := by
            rw [Nat.mod_eq_of_lt h.isLt, Nat.mod_eq_of_lt (by have := h.isLt; omega)]
          rw [hmod]; congr 1; have := h.isLt; omega
      have hs2 : G.mul (G.mul (true, g) (false, h')) (false, h') = (true, Z.mul (Z.mul g h) h) := by
        rw [hs1]; apply Prod.ext; rfl; apply Fin.ext; dsimp only [G, dicyclicGroup, Z, zmGroup, h']
        by_cases h0 : h.val = 0
        · rw [h0]; simp [Nat.mod_eq_of_lt (Nat.mod_lt _ hm2)]
        · have hmod : (2 * m - h.val % (2 * m)) % (2 * m) = 2 * m - h.val := by
            rw [Nat.mod_eq_of_lt h.isLt, Nat.mod_eq_of_lt (by have := h.isLt; omega)]
          rw [hmod]; congr 1; have := h.isLt; omega
      apply hA (true, g) (false, h') hh' h1
      · rw [hs1]; exact h2
      · rw [hs2]; exact h3
    · rintro ⟨j, hAj⟩ i hAi
      let r : Fin (2 * m) := Z.mul j (Z.inv i)
      have hmid : G.mul (false, i) (true, r) = (true, j) := by
        apply Prod.ext; rfl; change Z.mul i (Z.mul j (Z.inv i)) = j
        rw [zmGroup_comm (2 * m) hm2 i, Z.mul_assoc, Z.mul_left_inv, Z.mul_one]
      exact Classical.byContradiction fun hneF => by
        have hT : A (false, ⟨(i.val + m) % (2 * m), Nat.mod_lt _ hm2⟩) = true := by
          cases h : A (false, ⟨(i.val + m) % (2 * m), Nat.mod_lt _ hm2⟩) <;> simp_all
        have hbad := hA (false, i) (true, r) (hsq_ne1 r) hAi (by rw [hmid]; exact hAj)
        rw [hstep_antip false i r] at hbad; exact hbad hT
    · rintro ⟨i, hAi⟩ j hAj
      let r : Fin (2 * m) := ⟨(j.val + 2 * m - i.val + m) % (2 * m), Nat.mod_lt _ hm2⟩
      have hmid : G.mul (true, j) (true, r) = (false, i) := by
        apply Prod.ext; rfl; apply Fin.ext; dsimp only [G, dicyclicGroup, r]
        have hi := i.isLt; have hj := j.isLt
        have hmod_r : (j.val + 2 * m - i.val + m) % (2 * m) =
            if j.val + m < i.val then j.val + 3 * m - i.val
            else if j.val < i.val + m then j.val + m - i.val
            else j.val - i.val - m := by
          by_cases c1 : j.val + m < i.val
          · simp only [c1, ↓reduceIte]
            rw [show j.val + 2 * m - i.val + m = j.val + 3 * m - i.val by omega]
            exact Nat.mod_eq_of_lt (by omega)
          · by_cases c2 : j.val < i.val + m
            · simp only [c1, c2, ↓reduceIte]
              have : j.val + 2 * m - i.val + m = (j.val + m - i.val) + 2 * m := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            · simp only [c1, c2, ↓reduceIte]
              have : j.val + 2 * m - i.val + m = (j.val - i.val - m) + 2 * (2 * m) := by omega
              rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod_r]
        split
        · have : j.val + 2 * m - (j.val + 3 * m - i.val) + m = i.val := by omega
          rw [this, Nat.mod_eq_of_lt hi]
        · split
          · have : j.val + 2 * m - (j.val + m - i.val) + m = i.val + 2 * m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
          · have : j.val + 2 * m - (j.val - i.val - m) + m = i.val + 2 * (2 * m) := by omega
            rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
      exact Classical.byContradiction fun hneF => by
        have hT : A (true, ⟨(j.val + m) % (2 * m), Nat.mod_lt _ hm2⟩) = true := by
          cases h : A (true, ⟨(j.val + m) % (2 * m), Nat.mod_lt _ hm2⟩) <;> simp_all
        have hbad := hA (true, j) (true, r) (hsq_ne1 r) hAj (by rw [hmid]; exact hAi)
        rw [hstep_antip true j r] at hbad; exact hbad hT
  · rintro ⟨h0, h1, hno0, hno1⟩ ⟨sg, rg⟩ ⟨sh, rh⟩ hh hA1 hA2 hA3
    cases sh with
    | true =>
      rw [hstep_antip sg rg rh] at hA3
      cases sg with
      | false =>
        have hF := hno0 ⟨(G.mul (false, rg) (true, rh)).2, hA2⟩ rg hA1
        dsimp only at hF; rw [hA3] at hF; exact Bool.noConfusion hF
      | true =>
        have hF := hno1 ⟨(G.mul (true, rg) (true, rh)).2, hA2⟩ rg hA1
        dsimp only at hF; rw [hA3] at hF; exact Bool.noConfusion hF
    | false =>
      have hrh : Z.mul rh rh ≠ Z.one := fun he => hh (Prod.ext rfl he)
      cases sg with
      | false => exact h0 rg rh hrh hA1 hA2 hA3
      | true =>
        let rh' := Z.inv rh
        have hrh' : Z.mul rh' rh' ≠ Z.one := by
          intro h2'; apply hrh
          have : Z.mul (Z.mul rh rh) (Z.mul rh' rh') = Z.one := by
            rw [Z.mul_assoc, ← Z.mul_assoc rh rh' rh', Z.mul_right_inv, Z.one_mul, Z.mul_right_inv]
          rw [h2', Z.mul_one] at this; exact this
        have hs1 : G.mul (true, rg) (false, rh) = (true, Z.mul rg rh') := by
          apply Prod.ext; rfl; apply Fin.ext; dsimp only [G, dicyclicGroup, Z, zmGroup, rh']
          rw [Nat.add_mod_mod, Nat.mod_eq_of_lt rh.isLt]; congr 1; have := rh.isLt; omega
        have hs2 : G.mul (G.mul (true, rg) (false, rh)) (false, rh) = (true, Z.mul (Z.mul rg rh') rh') := by
          rw [hs1]; apply Prod.ext; rfl; apply Fin.ext; dsimp only [G, dicyclicGroup, Z, zmGroup, rh']
          have hle : rh.val ≤ 2 * m := Nat.le_of_lt rh.isLt
          have h2 : (Z.mul rg rh').val + 2 * m - rh.val = (Z.mul rg rh').val + (2 * m - rh.val) := by omega
          change ((Z.mul rg rh').val + 2 * m - rh.val) % (2 * m) = ((Z.mul rg rh').val + (2 * m - rh.val % (2 * m)) % (2 * m)) % (2 * m)
          rw [h2, Nat.add_mod_mod, Nat.mod_eq_of_lt rh.isLt]
        rw [hs1] at hA2; rw [hs2] at hA3
        exact h1 rg rh' hrh' hA1 hA2 hA3

/-- **THEOREM P2.5 (UNCONDITIONAL ALL-ODD-`m ≥ 5` EXACT DICYCLIC EQUATIONAL THEOREM + UNIQUE EXTREMIZER):**
    For EVERY odd `m ≥ 5`, `r_3^{eq,dist}(Dic_{4m}) = 2m` with UNIQUE extremizer `S = Dic_{4m} \ C_{2m}`! -/
theorem dicyclic_odd_eq3ap_exact_all_m (m : Nat) (hm : 5 ≤ m) (hodd : m % 2 = 1) :
    let hm2 : 2 ≤ m := by omega
    let G := dicyclicGroup m hm2
    let extSet : Bool × Fin (2 * m) → Bool := fun x => x.1
    (countBoolFin extSet = 2 * m ∧ Eq3APFreeDistinct G (fun x => extSet x = true)) ∧
    (∀ A : Bool × Fin (2 * m) → Bool, Eq3APFreeDistinct G (fun x => A x = true) →
      countBoolFin A ≤ 2 * m ∧
      (countBoolFin A = 2 * m → ∀ x, A x = extSet x)) := by
  have hm2 : 2 ≤ m := by omega
  have hm20 : 0 < 2 * m := by omega
  intro hm2' G extSet
  have hcnt_ext : countBoolFin extSet = 2 * m := by
    unfold countBoolFin
    have h1 : countFin (fun i : Fin (2 * m) => extSet (true, i)) = 2 * m := (countFin_eq_n_iff _).mpr (fun _ => rfl)
    have h0 : countFin (fun i : Fin (2 * m) => extSet (false, i)) = 0 := by
      unfold countFin
      have : (List.finRange (2 * m)).filter (fun _ => false) = [] := by
        induction (List.finRange (2 * m)) with | nil => rfl | cons _ _ ih => exact ih
      rw [this]; rfl
    omega
  have hfree_ext : Eq3APFreeDistinct G (fun x => extSet x = true) := by
    rintro ⟨sx, rx⟩ ⟨sy, ry⟩ ⟨sz, rz⟩ _ hxz _ heq hAx hAy hAz
    dsimp only [extSet] at hAx hAy hAz; subst hAx; subst hAy; subst hAz
    have hv := congrArg (fun p => p.2.val) heq; dsimp only [G, dicyclicGroup] at hv
    have hrx := rx.isLt; have hrz := rz.isLt
    have hry : (ry.val + 2 * m - ry.val + m) % (2 * m) = m := by
      have : ry.val + 2 * m - ry.val + m = m + 2 * m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hry] at hv
    have hreq : rx = rz := Fin.ext (by
      rw [nat_mod_cases_lt3 (by omega)] at hv
      split at hv
      · omega
      · split at hv <;> omega)
    subst hreq; exact hxz rfl
  refine ⟨⟨hcnt_ext, hfree_ext⟩, fun A hA => ?_⟩
  by_cases hexC : ∃ c : Fin (2 * m), A (false, c) = true
  · rcases hexC with ⟨c, hAc⟩
    let Z2 := zmGroup (2 * m) hm20
    let d : Fin (2 * m) := ⟨(2 * c.val + m) % (2 * m), Nat.mod_lt _ hm20⟩
    have hd0 : d.val ≠ 0 := by
      dsimp only [d]; have hc := c.isLt
      rw [nat_mod_cases_lt3 (by omega)]
      split
      · omega
      · split <;> omega
    let fS : Fin (2 * m) → Fin (2 * m) := fun i => Z2.mul i (Z2.inv d)
    have hfS_inj : ∀ i1 i2, fS i1 = fS i2 → i1 = i2 := fun _ _ h => Z2.mul_right_cancel h
    have hfS_disj : ∀ i : Fin (2 * m), A (true, i) = true → A (true, fS i) = false := by
      intro i hAi
      have hne_ij : i ≠ fS i := by
        intro heq
        have h1 : Z2.mul i Z2.one = Z2.mul i (Z2.inv d) := by rw [Z2.mul_one]; exact heq
        have h2 := Z2.mul_left_cancel h1
        have h3 : d = Z2.one := by rw [← Z2.inv_inv d, ← h2]; apply Fin.ext; dsimp only [Z2, zmGroup]; simp
        exact hd0 (congrArg Fin.val h3)
      have hmul : G.mul (true, i) (true, fS i) = G.mul (false, c) (false, c) := by
        apply Prod.ext; rfl; apply Fin.ext; dsimp only [G, dicyclicGroup, fS, Z2, zmGroup]
        have hi := i.isLt; have hd := d.isLt
        have hinv_val : (2 * m - d.val % (2 * m)) % (2 * m) = 2 * m - d.val := by
          rw [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt (by omega)]
        rw [hinv_val]
        have hd_add_m : (d.val + m) % (2 * m) = (c.val + c.val) % (2 * m) := by
          dsimp only [d]; rw [Nat.mod_add_mod]
          have : 2 * c.val + m + m = (c.val + c.val) + 2 * m := by omega
          rw [this, Nat.add_mod_right]
        by_cases hle : d.val ≤ i.val
        · have hmod : (i.val + (2 * m - d.val)) % (2 * m) = i.val - d.val := by
            have : i.val + (2 * m - d.val) = (i.val - d.val) + 2 * m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          have : i.val + 2 * m - (i.val - d.val) + m = (d.val + m) + 2 * m := by omega
          rw [this, Nat.add_mod_right, hd_add_m]
        · have hmod : (i.val + (2 * m - d.val)) % (2 * m) = i.val + 2 * m - d.val := by
            rw [show i.val + (2 * m - d.val) = i.val + 2 * m - d.val by omega]; exact Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          have : i.val + 2 * m - (i.val + 2 * m - d.val) + m = d.val + m := by omega
          rw [this, hd_add_m]
      exact Classical.byContradiction fun hneF => by
        have hT : A (true, fS i) = true := by cases h : A (true, fS i) <;> simp_all
        exact hA (true, i) (false, c) (true, fS i)
          (by intro h; cases h) (fun h => hne_ij (congrArg Prod.snd h)) (by intro h; cases h)
          hmul hAi hAc hT
    have hS_le : 2 * countFin (fun i => A (true, i)) ≤ 2 * m :=
      countFin_le_half_of_inj_disjoint (fun i => A (true, i)) fS hfS_inj hfS_disj
    let Aeven : Fin m → Bool := fun k => A (false, ⟨2 * k.val, by omega⟩)
    let Aodd  : Fin m → Bool := fun k => A (false, ⟨2 * k.val + 1, by omega⟩)
    have hC_split : countFin (fun i : Fin (2 * m) => A (false, i)) = countFin Aeven + countFin Aodd := by
      unfold countFin
      let Lall := (List.finRange (2 * m)).filter (fun i => A (false, i))
      let Le := ((List.finRange m).filter Aeven).map (fun k : Fin m => (⟨2 * k.val, by omega⟩ : Fin (2 * m)))
      let Lo := ((List.finRange m).filter Aodd).map (fun k : Fin m => (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m)))
      have hnd_e : Le.Nodup := list_nodup_map (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
        (list_nodup_filter Aeven (List.nodup_finRange m))
      have hnd_o : Lo.Nodup := list_nodup_map (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
        (list_nodup_filter Aodd (List.nodup_finRange m))
      have hnd_eo : (Le ++ Lo).Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd_e, hnd_o, fun a ha b hb heq => ?_⟩
        subst heq
        rcases List.mem_map.mp ha with ⟨k1, _, rfl⟩
        rcases List.mem_map.mp hb with ⟨k2, _, he⟩
        have := congrArg Fin.val he; dsimp only at this; omega
      have hsub1 : ∀ x ∈ Lall, x ∈ Le ++ Lo := by
        intro x hx; have hAx := (List.mem_filter.mp hx).2; have hxlt := x.isLt
        by_cases hp : x.val % 2 = 0
        · apply List.mem_append_left
          refine List.mem_map.mpr ⟨⟨x.val / 2, by omega⟩, List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩, Fin.ext (by dsimp only; omega)⟩
          have hx_eq : (⟨2 * (x.val / 2), by omega⟩ : Fin (2 * m)) = x := Fin.ext (by dsimp only; omega)
          dsimp only [Aeven]; rw [hx_eq]; exact hAx
        · apply List.mem_append_right
          refine List.mem_map.mpr ⟨⟨x.val / 2, by omega⟩, List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩, Fin.ext (by dsimp only; omega)⟩
          have hx_eq : (⟨2 * (x.val / 2) + 1, by omega⟩ : Fin (2 * m)) = x := Fin.ext (by dsimp only; omega)
          dsimp only [Aodd]; rw [hx_eq]; exact hAx
      have hsub2 : ∀ x ∈ Le ++ Lo, x ∈ Lall := by
        intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨k, hk, rfl⟩; exact List.mem_filter.mpr ⟨List.mem_finRange _, (List.mem_filter.mp hk).2⟩
        · rcases List.mem_map.mp h2 with ⟨k, hk, rfl⟩; exact List.mem_filter.mpr ⟨List.mem_finRange _, (List.mem_filter.mp hk).2⟩
      have h1 := list_nodup_len_le (list_nodup_filter _ (List.nodup_finRange (2 * m))) hsub1
      have h2 := list_nodup_len_le hnd_eo hsub2
      rw [List.length_append, List.length_map, List.length_map] at h1 h2
      dsimp only [Lall] at h1 h2; omega
    have hAe_free : Zm3APFree Aeven := by
      intro x y z hxy hxz hyz hmod hAx hAy
      exact Classical.byContradiction fun hneF => by
        have hAz : Aeven z = true := by cases h : Aeven z <;> simp_all
        have hmul : G.mul (false, ⟨2 * x.val, by omega⟩) (false, ⟨2 * z.val, by omega⟩) =
            G.mul (false, ⟨2 * y.val, by omega⟩) (false, ⟨2 * y.val, by omega⟩) := by
          apply Prod.ext; rfl; apply Fin.ext; dsimp only [G, dicyclicGroup]
          have h1 : 2 * x.val + 2 * z.val = 2 * (x.val + z.val) := by omega
          have h2 : 2 * y.val + 2 * y.val = 2 * (2 * y.val) := by omega
          rw [h1, h2, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hmod]
        exact hA (false, ⟨2 * x.val, by omega⟩) (false, ⟨2 * y.val, by omega⟩) (false, ⟨2 * z.val, by omega⟩)
          (fun h => hxy (Fin.ext (by have := congrArg (fun p => p.2.val) h; dsimp only at this; omega)))
          (fun h => hxz (Fin.ext (by have := congrArg (fun p => p.2.val) h; dsimp only at this; omega)))
          (fun h => hyz (Fin.ext (by have := congrArg (fun p => p.2.val) h; dsimp only at this; omega)))
          hmul hAx hAy hAz
    have hAo_free : Zm3APFree Aodd := by
      intro x y z hxy hxz hyz hmod hAx hAy
      exact Classical.byContradiction fun hneF => by
        have hAz : Aodd z = true := by cases h : Aodd z <;> simp_all
        have hmul : G.mul (false, ⟨2 * x.val + 1, by omega⟩) (false, ⟨2 * z.val + 1, by omega⟩) =
            G.mul (false, ⟨2 * y.val + 1, by omega⟩) (false, ⟨2 * y.val + 1, by omega⟩) := by
          apply Prod.ext; rfl; apply Fin.ext; dsimp only [G, dicyclicGroup]
          have h1 : 2 * x.val + 1 + (2 * z.val + 1) = 2 * (x.val + z.val + 1) := by omega
          have h2 : 2 * y.val + 1 + (2 * y.val + 1) = 2 * (2 * y.val + 1) := by omega
          rw [h1, h2, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left,
              Nat.add_mod (x.val + z.val) 1, hmod, ← Nat.add_mod (2 * y.val) 1]
        exact hA (false, ⟨2 * x.val + 1, by omega⟩) (false, ⟨2 * y.val + 1, by omega⟩) (false, ⟨2 * z.val + 1, by omega⟩)
          (fun h => hxy (Fin.ext (by have := congrArg (fun p => p.2.val) h; dsimp only at this; omega)))
          (fun h => hxz (Fin.ext (by have := congrArg (fun p => p.2.val) h; dsimp only at this; omega)))
          (fun h => hyz (Fin.ext (by have := congrArg (fun p => p.2.val) h; dsimp only at this; omega)))
          hmul hAx hAy hAz
    have he := r3_odd_cyclic_strict_half m hm hodd Aeven hAe_free
    have ho := r3_odd_cyclic_strict_half m hm hodd Aodd hAo_free
    unfold countBoolFin; exact ⟨by omega, fun heq => by omega⟩
  · have hallC : ∀ i : Fin (2 * m), A (false, i) = false := fun i =>
      Classical.byContradiction fun hne => hexC ⟨i, by cases h : A (false, i) <;> simp_all⟩
    have hC0 : countFin (fun i : Fin (2 * m) => A (false, i)) = 0 := by
      unfold countFin
      cases hf : (List.finRange (2 * m)).filter (fun i => A (false, i)) with
      | nil => rfl
      | cons a _ =>
        have hm' : a ∈ (List.finRange (2 * m)).filter (fun i => A (false, i)) := by rw [hf]; exact List.mem_cons_self ..
        have hT := (List.mem_filter.mp hm').2; rw [hallC a] at hT; exact Bool.noConfusion hT
    have hS_le : countFin (fun i : Fin (2 * m) => A (true, i)) ≤ 2 * m := countFin_le _
    unfold countBoolFin
    refine ⟨by omega, fun heq => ?_⟩
    have hallS : ∀ i : Fin (2 * m), A (true, i) = true := (countFin_eq_n_iff _).mp (by omega)
    rintro ⟨sx, rx⟩; cases sx with | false => exact hallC rx | true => exact hallS rx

/-! ### Part 2: Pure-Kernel Exact Cyclic Seeds (`ℤ_9`, `ℤ_{13}`, `ℤ_{14}`, `ℤ_{14}^{no-antip}`, `ℤ_{15}`) -/

/-- Popcount of the lowest `n` bits of a `Nat` mask. -/
def popN : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, m => (if m.testBit k then 1 else 0) + popN k m

/-- Encode a boolean function `A : Fin n → Bool` as an `n`-bit `Nat` mask. -/
def maskOfFin {n : Nat} (A : Fin n → Bool) : Nat :=
  (List.finRange n).foldl (fun acc i => if A i then acc ||| (1 <<< i.val) else acc) 0

theorem maskOfFin_testBit {n : Nat} (A : Fin n → Bool) (i : Fin n) :
    (maskOfFin A).testBit i.val = A i := by
  have hfold : ∀ (L : List (Fin n)) (acc : Nat),
      L.Nodup →
      (L.foldl (fun a j => if A j then a ||| (1 <<< j.val) else a) acc).testBit i.val =
        (if i ∈ L then (acc.testBit i.val || A i) else acc.testBit i.val) := by
    intro L
    induction L with
    | nil => intro acc _; simp
    | cons x xs ih =>
      intro acc hnd
      rw [List.nodup_cons] at hnd
      simp only [List.foldl_cons]
      rw [ih _ hnd.2]
      by_cases hix : i = x
      · subst hix
        have hnot : i ∉ xs := hnd.1
        simp only [hnot, ↓reduceIte, List.mem_cons_self]
        cases hAi : A i with
        | false => simp
        | true => simp [Nat.testBit_or, Nat.testBit_shiftLeft]
      · have hne : x.val ≠ i.val := fun h => hix (Fin.ext h.symm)
        have hbit : (if A x then acc ||| (1 <<< x.val) else acc).testBit i.val = acc.testBit i.val := by
          cases A x with
          | false => rfl
          | true =>
            simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
            by_cases hge : i.val ≥ x.val
            · have hpos : i.val - x.val ≠ 0 := by omega
              have h1 : (1 : Nat).testBit (i.val - x.val) = false := by
                cases hdiff : i.val - x.val with
                | zero => omega
                | succ k => simp [Nat.testBit_succ]
              simp [hge, h1]
            · simp [hge]
        rw [hbit]
        simp [List.mem_cons, hix]
  unfold maskOfFin
  rw [hfold (List.finRange n) 0 (List.nodup_finRange n)]
  simp [List.mem_finRange]

theorem maskOfFin_lt {n : Nat} (A : Fin n → Bool) : maskOfFin A < 2 ^ n := by
  have hfold : ∀ (L : List (Fin n)) (acc : Nat), acc < 2 ^ n →
      L.foldl (fun a j => if A j then a ||| (1 <<< j.val) else a) acc < 2 ^ n := by
    intro L
    induction L with
    | nil => intro acc h; exact h
    | cons x xs ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      cases A x with
      | false => exact hacc
      | true =>
        simp only [↓reduceIte]
        have h1 : 1 <<< x.val < 2 ^ n := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.pow_lt_pow_right (by decide) x.isLt
        exact Nat.or_lt_two_pow hacc h1
  exact hfold (List.finRange n) 0 (Nat.pow_pos (by decide))

theorem popN_maskOfFin {n : Nat} (A : Fin n → Bool) : popN n (maskOfFin A) = countFin A := by
  unfold countFin
  have haux : ∀ k (hk : k ≤ n),
      popN k (maskOfFin A) = ((List.finRange n).filter (fun i => decide (i.val < k) && A i)).length := by
    intro k
    induction k with
    | zero =>
      intro _; simp only [popN]
      have : (List.finRange n).filter (fun i : Fin n => decide (i.val < 0) && A i) = [] := by
        induction (List.finRange n) with
        | nil => rfl
        | cons a t ih => simp
      rw [this]; rfl
    | succ k ih =>
      intro hk
      simp only [popN, ih (by omega)]
      have hbit := maskOfFin_testBit A ⟨k, hk⟩
      dsimp only at hbit
      rw [hbit]
      let L1 := (List.finRange n).filter (fun i : Fin n => decide (i.val < k) && A i)
      let L2 := (List.finRange n).filter (fun i : Fin n => decide (i.val < k + 1) && A i)
      cases hAk : A ⟨k, hk⟩ with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have heq : L1 = L2 := by
          dsimp only [L1, L2]
          apply List.filter_congr
          intro i _
          by_cases hik : i.val = k
          · have hi_eq : i = ⟨k, hk⟩ := Fin.ext hik; rw [hi_eq, hAk]; simp
          · have hiff : (i.val < k) ↔ (i.val < k + 1) := by omega
            simp [hiff]
        change L1.length = L2.length; rw [heq]
      | true =>
        simp only [↓reduceIte]
        have hmem : (⟨k, hk⟩ : Fin n) ∈ L2 := List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hAk]⟩
        have hnd1 : L1.Nodup := list_nodup_filter _ (List.nodup_finRange n)
        have hnd2 : L2.Nodup := list_nodup_filter _ (List.nodup_finRange n)
        have hsub1 : ∀ x ∈ L1, x ∈ L2.erase ⟨k, hk⟩ := by
          intro x hx
          have hc := (List.mem_filter.mp hx).2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          have hne : x ≠ ⟨k, hk⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
          rw [List.mem_erase_of_ne hne]
          exact List.mem_filter.mpr ⟨List.mem_finRange x, by simp [hc.2]; omega⟩
        have hsub2 : ∀ x ∈ L2.erase ⟨k, hk⟩, x ∈ L1 := by
          intro x hx
          have hne : x ≠ ⟨k, hk⟩ := fun h => by subst h; exact (List.Nodup.not_mem_erase hnd2) hx
          rw [List.mem_erase_of_ne hne, List.mem_filter] at hx
          have hc := hx.2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          have hne_v : x.val ≠ k := fun h => hne (Fin.ext h)
          exact List.mem_filter.mpr ⟨List.mem_finRange x, by simp [hc.2]; omega⟩
        have h1 := list_nodup_len_le hnd1 hsub1
        have h2 := list_nodup_len_le (hnd2.erase ⟨k, hk⟩) hsub2
        have h3 := List.length_erase_of_mem hmem
        have h4 : 0 < L2.length := List.length_pos_of_mem hmem
        change 1 + L1.length = L2.length
        omega
  rw [haux n (Nat.le_refl n)]
  congr 1
  apply List.filter_congr
  intro i _
  simp [i.isLt]

/-- Pure-kernel cyclic 3-AP upper bound verifier (DFS over `Fin m`, branching with `0 ∈ S`
    via translation invariance, optional antipodal prohibition). -/
def zmKillPair (m u v : Nat) : Nat :=
  let w1 := (2 * v + m - u) % m
  let w2 := (2 * u + m - v) % m
  let base :=
    (if (2 * (v + m - u)) % m == 0 then 0 else (1 <<< w1) ||| (1 <<< w2))
  -- Also midpoint `w3`: `2*w3 ≡ u + v (mod m)` with `2*(w3 - u) ≢ 0 (mod m)`!
  (List.range m).foldl (fun acc w =>
    if (2 * w) % m == (u + v) % m && (2 * (w + m - u)) % m != 0 then acc ||| (1 <<< w) else acc) base

/-- Verify NO valid `ℤ/mℤ` subset `S` with `chosen ⊆ S ⊆ chosen ∪ av` has `|S| > bound`. -/
def verifyZmBound (m bound : Nat) (noAntip : Bool) : Nat → Nat → Nat → Nat → Bool
  | 0, _, sz, av => sz + popN m av ≤ bound
  | fuel + 1, chosen, sz, av =>
      if sz > bound then false
      else if sz + popN m av ≤ bound then true
      else
        match (List.range m).find? (fun v => av.testBit v) with
        | none => sz ≤ bound
        | some v =>
          let full := (1 <<< m) - 1
          let kill3 := (List.range m).foldl (fun acc u =>
            if chosen.testBit u then acc ||| zmKillPair m u v else acc) 0
          let kill2 := if noAntip && m % 2 == 0 then (1 <<< ((v + m / 2) % m)) else 0
          let avOut := av &&& (full ^^^ (1 <<< v))
          let avIn  := avOut &&& (full ^^^ (kill3 ||| kill2))
          verifyZmBound m bound noAntip fuel (chosen ||| (1 <<< v)) (sz + 1) avIn &&
          verifyZmBound m bound noAntip fuel chosen sz avOut

theorem nat_and_testBit_false (M K v : Nat) (h0 : (M &&& K) = 0) (hK : K.testBit v = true) :
    M.testBit v = false := by
  have h := congrArg (fun x => x.testBit v) h0
  simp only [Nat.testBit_and, Nat.zero_testBit, hK, Bool.and_true] at h; exact h

/-- Soundness of `verifyZmBound`: any `Prog3APFree (zmGroup m)` (and optionally `NoAntipodal`)
    mask `S < 2^m` with `chosen ⊆ S ⊆ chosen ∪ av` satisfies `popN m S ≤ bound`! -/
theorem verifyZmBound_sound (m bound : Nat) (hm : 2 ≤ m) (noAntip : Bool) :
    ∀ (fuel chosen sz av : Nat) (A : Fin m → Bool),
      verifyZmBound m bound noAntip fuel chosen sz av = true →
      Prog3APFree (zmGroup m (by omega)) (fun i => A i = true) →
      (noAntip = true → m % 2 = 0 → ∀ i : Fin m, A i = true →
        A ⟨(i.val + m / 2) % m, Nat.mod_lt _ (by omega)⟩ = false) →
      chosen < 2 ^ m → av < 2 ^ m →
      popN m chosen = sz →
      (chosen &&& av) = 0 →
      (∀ i : Fin m, chosen.testBit i.val = true → A i = true) →
      (∀ i : Fin m, A i = true → chosen.testBit i.val = true ∨ av.testBit i.val = true) →
      countFin A ≤ bound := by
  have hm0 : 0 < m := by omega
  let Z := zmGroup m hm0
  -- Helper: `popN m (maskOfFin A) ≤ popN m chosen + popN m av`
  have hpop_le : ∀ (k M1 M2 : Nat), (∀ i < k, M1.testBit i = true → M2.testBit i = true) →
      popN k M1 ≤ popN k M2 := by
    intro k M1 M2 hsub
    induction k with
    | zero => simp [popN]
    | succ k ih =>
      simp only [popN]; have h1 := ih (fun i hi => hsub i (by omega))
      cases hb1 : M1.testBit k with
      | false => simp; omega
      | true => have hb2 := hsub k (by omega) hb1; simp [hb2]; omega
  have hpop_add : ∀ (k M1 M2 M3 : Nat),
      (∀ i < k, M1.testBit i = true → M2.testBit i = false) →
      (∀ i < k, M3.testBit i = true ↔ M1.testBit i = true ∨ M2.testBit i = true) →
      popN k M3 = popN k M1 + popN k M2 := by
    intro k M1 M2 M3 hdisj hiff
    induction k with
    | zero => simp [popN]
    | succ k ih =>
      simp only [popN]; have h1 := ih (fun i hi => hdisj i (by omega)) (fun i hi => hiff i (by omega))
      cases hA : M1.testBit k <;> cases hB : M2.testBit k
      · have hC : M3.testBit k = false := by
          cases hC' : M3.testBit k
          · rfl
          · exfalso; rcases (hiff k (by omega)).mp hC' with h | h <;> simp_all
        simp [hC]; omega
      · have hC : M3.testBit k = true := (hiff k (by omega)).mpr (Or.inr hB); simp [hC]; omega
      · have hC : M3.testBit k = true := (hiff k (by omega)).mpr (Or.inl hA); simp [hC]; omega
      · exfalso; have := hdisj k (by omega) hA; rw [hB] at this; exact Bool.noConfusion this
  have hpop_bound : ∀ (chosen av : Nat) (A : Fin m → Bool),
      (chosen &&& av) = 0 →
      (∀ i : Fin m, chosen.testBit i.val = true → A i = true) →
      (∀ i : Fin m, A i = true → chosen.testBit i.val = true ∨ av.testBit i.val = true) →
      countFin A ≤ popN m chosen + popN m av := by
    intro c a A hdisj hsub hcov
    rw [← popN_maskOfFin A]
    have hsplit : popN m (maskOfFin A) = popN m c + popN m (maskOfFin A &&& a) := by
      apply hpop_add m c (maskOfFin A &&& a) (maskOfFin A)
      · intro i hi hc; simp only [Nat.testBit_and]
        have ha := nat_and_testBit_false a c i (by rw [Nat.and_comm]; exact hdisj) hc; simp [ha]
      · intro i hi
        rw [maskOfFin_testBit A ⟨i, hi⟩]
        constructor
        · intro hAi; rcases hcov ⟨i, hi⟩ hAi with hc | ha
          · left; exact hc
          · right; simp [Nat.testBit_and, maskOfFin_testBit A ⟨i, hi⟩, hAi, ha]
        · rintro (hc | hsa)
          · exact hsub ⟨i, hi⟩ hc
          · simp only [Nat.testBit_and, Bool.and_eq_true, maskOfFin_testBit A ⟨i, hi⟩] at hsa; exact hsa.1
    have hle := hpop_le m (maskOfFin A &&& a) a (fun i _ h => by
      simp only [Nat.testBit_and, Bool.and_eq_true] at h; exact h.2)
    omega
  -- Key soundness of `zmKillPair`: if `A u = true`, `A v = true`, and `(zmKillPair m u v).testBit w = true`, then `A w = false`!
  have hkill_sound : ∀ (A : Fin m → Bool), Prog3APFree Z (fun i => A i = true) →
      ∀ (u v w : Fin m), A u = true → A v = true → (zmKillPair m u.val v.val).testBit w.val = true →
      A w = false := by
    intro A hfree u v w hAu hAv hbit
    unfold zmKillPair at hbit
    have hfold : ∀ (L : List Nat) (acc : Nat),
        (L.foldl (fun a x => if (2 * x) % m == (u.val + v.val) % m && (2 * (x + m - u.val)) % m != 0 then a ||| (1 <<< x) else a) acc).testBit w.val = true →
        acc.testBit w.val = true ∨ ((2 * w.val) % m = (u.val + v.val) % m ∧ (2 * (w.val + m - u.val)) % m ≠ 0) := by
      intro L
      induction L with
      | nil => intro acc h; left; exact h
      | cons x xs ih =>
        intro acc h
        simp only [List.foldl_cons] at h
        rcases ih _ h with hacc | hmid
        · split at hacc
          · rename_i hcond
            simp only [Nat.testBit_or, Bool.or_eq_true] at hacc
            rcases hacc with h1 | h2
            · left; exact h1
            · right
              simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h2
              have hwx : w.val = x := by
                cases hd : w.val - x with
                | zero => omega
                | succ k => rw [hd] at h2; simp [Nat.testBit_succ] at h2
              subst hwx
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
              exact hcond
          · left; exact hacc
        · right; exact hmid
    have h1l : ∀ a b : Nat, ((1 <<< a) : Nat).testBit b = true → b = a := by
      intro a b h
      simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      cases hd : b - a with
      | zero => omega
      | succ k => rw [hd] at h; simp [Nat.testBit_succ] at h
    rcases hfold (List.range m) _ hbit with hbase | ⟨hmid_eq, hmid_ne⟩
    · by_cases hstep : (2 * (v.val + m - u.val)) % m = 0
      · simp [hstep] at hbase
      · simp only [beq_iff_eq, hstep, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true] at hbase
        rcases hbase with hw1 | hw2
        · have hweq := h1l _ _ hw1
          -- `w = 2v - u`, so `(u, v, w)` is a right 3-AP with step `h = v - u`!
          let h : Fin m := ⟨(v.val + m - u.val) % m, Nat.mod_lt _ hm0⟩
          have hh : Z.mul h h ≠ Z.one := by
            intro he; have hv := congrArg Fin.val he; dsimp only [Z, zmGroup, h] at hv
            rw [Nat.mod_add_mod, Nat.add_mod_mod] at hv
            have : (v.val + m - u.val) + (v.val + m - u.val) = 2 * (v.val + m - u.val) := by omega
            rw [this] at hv; exact hstep hv
          have hs1 : Z.mul u h = v := by
            apply Fin.ext; dsimp only [Z, zmGroup, h]
            rw [Nat.add_mod_mod]
            have : u.val + (v.val + m - u.val) = v.val + m := by have := u.isLt; omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
          have hs2 : Z.mul (Z.mul u h) h = w := by
            rw [hs1]; apply Fin.ext; dsimp only [Z, zmGroup, h]
            rw [Nat.add_mod_mod, hweq]; congr 1; have := u.isLt; omega
          exact Classical.byContradiction fun hneF => by
            have hT : A w = true := by cases h' : A w with | true => rfl | false => exact absurd h' hneF
            exact hfree u h hh hAu (by rw [hs1]; exact hAv) (by rw [hs2]; exact hT)
        · have hweq := h1l _ _ hw2
          -- `w = 2u - v`, so `(v, u, w)` is a right 3-AP with step `h = u - v`!
          let h : Fin m := ⟨(u.val + m - v.val) % m, Nat.mod_lt _ hm0⟩
          have hh : Z.mul h h ≠ Z.one := by
            intro he; have hv := congrArg Fin.val he; dsimp only [Z, zmGroup, h] at hv
            rw [Nat.mod_add_mod, Nat.add_mod_mod] at hv
            have hu := u.isLt; have hv' := v.isLt
            have hsum : ((u.val + m - v.val) + (u.val + m - v.val)) + (2 * (v.val + m - u.val)) = 4 * m := by omega
            have hadd := Nat.add_mod ((u.val + m - v.val) + (u.val + m - v.val)) (2 * (v.val + m - u.val)) m
            rw [hsum, Nat.mul_mod_left, hv, Nat.zero_add, Nat.mod_mod] at hadd
            exact hstep hadd.symm
          have hs1 : Z.mul v h = u := by
            apply Fin.ext; dsimp only [Z, zmGroup, h]
            rw [Nat.add_mod_mod]
            have : v.val + (u.val + m - v.val) = u.val + m := by have := v.isLt; omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
          have hs2 : Z.mul (Z.mul v h) h = w := by
            rw [hs1]; apply Fin.ext; dsimp only [Z, zmGroup, h]
            rw [Nat.add_mod_mod, hweq]; congr 1; have := v.isLt; omega
          exact Classical.byContradiction fun hneF => by
            have hT : A w = true := by cases h' : A w with | true => rfl | false => exact absurd h' hneF
            exact hfree v h hh hAv (by rw [hs1]; exact hAu) (by rw [hs2]; exact hT)
    · -- Midpoint `(u, w, v)` with step `h = w - u`!
      let h : Fin m := ⟨(w.val + m - u.val) % m, Nat.mod_lt _ hm0⟩
      have hh : Z.mul h h ≠ Z.one := by
        intro he; have hv := congrArg Fin.val he; dsimp only [Z, zmGroup, h] at hv
        rw [Nat.mod_add_mod, Nat.add_mod_mod] at hv
        have : (w.val + m - u.val) + (w.val + m - u.val) = 2 * (w.val + m - u.val) := by omega
        rw [this] at hv; exact hmid_ne hv
      have hs1 : Z.mul u h = w := by
        apply Fin.ext; dsimp only [Z, zmGroup, h]
        rw [Nat.add_mod_mod]
        have : u.val + (w.val + m - u.val) = w.val + m := by have := u.isLt; omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt w.isLt]
      have hs2 : Z.mul (Z.mul u h) h = v := by
        rw [hs1]; apply Fin.ext; dsimp only [Z, zmGroup, h]
        rw [Nat.add_mod_mod]
        have hu := u.isLt; have hw := w.isLt; have hv' := v.isLt
        have hsum : (w.val + (w.val + m - u.val)) % m = v.val := by
          have h1 : (w.val + (w.val + m - u.val) + u.val) % m = (2 * w.val) % m := by
            have : w.val + (w.val + m - u.val) + u.val = 2 * w.val + m := by omega
            rw [this, Nat.add_mod_right]
          have h2 : (v.val + u.val) % m = (2 * w.val) % m := by rw [Nat.add_comm, hmid_eq]
          have hmod_eq : (w.val + (w.val + m - u.val) + u.val) % m = (v.val + u.val) % m := h1.trans h2.symm
          have hZeq : Z.mul ⟨(w.val + (w.val + m - u.val)) % m, Nat.mod_lt _ hm0⟩ u = Z.mul v u := by
            apply Fin.ext; dsimp only [Z, zmGroup]; rw [Nat.mod_add_mod]; exact hmod_eq
          exact congrArg Fin.val (Z.mul_right_cancel hZeq)
        exact hsum
      exact Classical.byContradiction fun hneF => by
        have hT : A w = true := by cases h' : A w with | true => rfl | false => exact absurd h' hneF
        exact hfree u h hh hAu (by rw [hs1]; exact hT) (by rw [hs2]; exact hAv)
  -- Main induction on fuel:
  intro fuel
  induction fuel with
  | zero =>
    intro c sz av A hv _ _ _ _ hpopc hdisj hsub hcov
    simp only [verifyZmBound, decide_eq_true_eq] at hv
    have := hpop_bound c av A hdisj hsub hcov; omega
  | succ fuel ih =>
    intro c sz av A hv hfree hna hclt havlt hpopc hdisj hsub hcov
    simp only [verifyZmBound] at hv
    split at hv
    · exact Bool.noConfusion hv
    · split at hv
      · have := hpop_bound c av A hdisj hsub hcov; omega
      · split at hv
        · rename_i hnone
          have hav0 : ∀ i : Fin m, av.testBit i.val = false := by
            intro i
            have := List.find?_eq_none.mp hnone i.val (List.mem_range.mpr i.isLt)
            cases h : av.testBit i.val <;> simp_all
          have hle : countFin A ≤ sz := by
            rw [← hpopc, ← popN_maskOfFin A]
            exact hpop_le m (maskOfFin A) c (fun i hi hbi => by
              rw [maskOfFin_testBit A ⟨i, hi⟩] at hbi
              rcases hcov ⟨i, hi⟩ hbi with hc | ha
              · exact hc
              · rw [hav0 ⟨i, hi⟩] at ha; exact Bool.noConfusion ha)
          simp only [decide_eq_true_eq] at hv; omega
        · rename_i v hsome
          have hvp := List.find?_some hsome
          have hvlt : v < m := List.mem_range.mp (List.mem_of_find?_eq_some hsome)
          simp only [Bool.and_eq_true] at hv
          let full := (1 <<< m) - 1
          have hfull_bit : ∀ i < m, full.testBit i = true := by
            intro i hi
            dsimp only [full]
            rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
            exact decide_eq_true hi
          have hbit_1 : ∀ a b : Nat, ((1 <<< a) : Nat).testBit b = decide (b = a) := by
            intro a b
            rw [Nat.testBit_shiftLeft]
            by_cases hba : b = a
            · subst hba; simp
            · simp only [decide_eq_false hba]
              by_cases hge : a ≤ b
              · cases hd : b - a with
                | zero => omega
                | succ k => simp [hge, Nat.testBit_succ]
              · simp [hge]
          have hcv_F : c.testBit v = false := nat_and_testBit_false c av v hdisj hvp
          let avOut := av &&& (full ^^^ (1 <<< v))
          have havOut_lt : avOut < 2 ^ m := by
            dsimp only [avOut]; rw [Nat.and_comm]; exact Nat.and_lt_two_pow _ havlt
          have havOut_bit : ∀ i < m, avOut.testBit i = (av.testBit i && decide (i ≠ v)) := by
            intro i hi
            dsimp only [avOut]
            rw [Nat.testBit_and, Nat.testBit_xor, hfull_bit i hi, hbit_1 v i]
            by_cases hiv : i = v <;> simp [hiv]
          by_cases hAv : A ⟨v, hvlt⟩ = true
          · -- Branch 1: `v ∈ A`!
            let kill3 := (List.range m).foldl (fun acc u =>
              if c.testBit u then acc ||| zmKillPair m u v else acc) 0
            let kill2 := if noAntip && m % 2 == 0 then (1 <<< ((v + m / 2) % m)) else 0
            let cIn := c ||| (1 <<< v)
            let avIn := avOut &&& (full ^^^ (kill3 ||| kill2))
            have hcIn_lt : cIn < 2 ^ m := Nat.or_lt_two_pow hclt (by
              rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hvlt)
            have havIn_lt : avIn < 2 ^ m := by
              dsimp only [avIn]; rw [Nat.and_comm]; exact Nat.and_lt_two_pow _ havOut_lt
            have hpop_cIn : popN m cIn = sz + 1 := by
              rw [← hpopc]
              have h1 : popN m (1 <<< v) = 1 := by
                have haux : ∀ k (hk : k ≤ m), popN k (1 <<< v) = if v < k then 1 else 0 := by
                  intro k; induction k with
                  | zero => intro _; simp [popN]
                  | succ k ih =>
                    intro hk; simp only [popN, ih (by omega), hbit_1 v k]
                    by_cases hvk : k = v
                    · subst hvk; simp
                    · by_cases hlt : v < k <;> simp [hvk, hlt] <;> omega
                rw [haux m (Nat.le_refl m)]; simp [hvlt]
              have hadd := hpop_add m c (1 <<< v) cIn
                (fun i _ hci => by rw [hbit_1 v i]; by_cases hiv : i = v; subst hiv; rw [hcv_F] at hci; exact Bool.noConfusion hci; simp [hiv])
                (fun i _ => by simp only [cIn, Nat.testBit_or, Bool.or_eq_true])
              omega
            have hdisj_In : (cIn &&& avIn) = 0 := by
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.zero_testBit]
              by_cases him : i < m
              · simp only [cIn, avIn, Nat.testBit_or, Nat.testBit_and, havOut_bit i him, hbit_1 v i]
                by_cases hiv : i = v
                · subst hiv; simp
                · cases hci : c.testBit i with
                  | false => simp [hiv]
                  | true =>
                    have havi := nat_and_testBit_false av c i (by rw [Nat.and_comm]; exact hdisj) hci
                    simp [havi]
              · have hpow : 2 ^ m ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
                have hc0 : cIn.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hcIn_lt hpow)
                rw [hc0]; rfl
            -- Check `kill3` soundness: if `kill3.testBit i = true` (`i < m`), then `A i = false`!
            have hkill3_F : ∀ i : Fin m, kill3.testBit i.val = true → A i = false := by
              intro i hbi
              have hf : ∀ (L : List Nat) (acc : Nat),
                  (L.foldl (fun a u => if c.testBit u then a ||| zmKillPair m u v else a) acc).testBit i.val = true →
                  acc.testBit i.val = true ∨ ∃ u ∈ L, c.testBit u = true ∧ (zmKillPair m u v).testBit i.val = true := by
                intro L; induction L with
                | nil => intro acc h; left; exact h
                | cons u us ihL =>
                  intro acc h; simp only [List.foldl_cons] at h
                  rcases ihL _ h with hacc | ⟨u', hu', hcu', hku'⟩
                  · cases hcu : c.testBit u with
                    | false => simp only [hcu, Bool.false_eq_true, ↓reduceIte] at hacc; left; exact hacc
                    | true =>
                      simp only [hcu, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true] at hacc
                      rcases hacc with h1 | h2
                      · left; exact h1
                      · right; exact ⟨u, List.mem_cons_self .., hcu, h2⟩
                  · right; exact ⟨u', List.mem_cons_of_mem u hu', hcu', hku'⟩
              rcases hf (List.range m) 0 hbi with h0 | ⟨u, hu, hcu, hku⟩
              · simp at h0
              · have hult : u < m := List.mem_range.mp hu
                exact hkill_sound A hfree ⟨u, hult⟩ ⟨v, hvlt⟩ i (hsub ⟨u, hult⟩ hcu) hAv hku
            have hkill2_F : ∀ i : Fin m, kill2.testBit i.val = true → A i = false := by
              intro i hbi
              dsimp only [kill2] at hbi
              cases hna_b : noAntip with
              | false => simp [hna_b] at hbi
              | true =>
                cases hm2 : (m % 2 == 0) with
                | false => simp [hna_b, hm2] at hbi
                | true =>
                  simp only [hna_b, hm2, Bool.and_self, ↓reduceIte, hbit_1, decide_eq_true_eq] at hbi
                  have hieq : i = ⟨(v + m / 2) % m, Nat.mod_lt _ hm0⟩ := Fin.ext hbi
                  rw [hieq]; exact hna hna_b (beq_iff_eq.mp hm2) ⟨v, hvlt⟩ hAv
            have hcov_In : ∀ i : Fin m, A i = true → cIn.testBit i.val = true ∨ avIn.testBit i.val = true := by
              intro i hAi
              by_cases hiv : i.val = v
              · left; simp [cIn, Nat.testBit_or, hbit_1, hiv]
              · rcases hcov i hAi with hc | ha
                · left; simp [cIn, Nat.testBit_or, hc]
                · right
                  have hk3 : kill3.testBit i.val = false := by
                    cases hk : kill3.testBit i.val
                    · rfl
                    · exfalso; have := hkill3_F i hk; rw [hAi] at this; exact Bool.noConfusion this
                  have hk2 : kill2.testBit i.val = false := by
                    cases hk : kill2.testBit i.val
                    · rfl
                    · exfalso; have := hkill2_F i hk; rw [hAi] at this; exact Bool.noConfusion this
                  simp [avIn, Nat.testBit_and, havOut_bit i.val i.isLt, ha, hiv,
                        Nat.testBit_xor, hfull_bit i.val i.isLt, Nat.testBit_or, hk3, hk2]
            have hv1 : verifyZmBound m bound noAntip fuel cIn (sz + 1) avIn = true := by
              dsimp only [cIn, avIn, avOut, kill3, kill2, full]
              simpa only [Bool.and_eq_true] using hv.1
            exact ih cIn (sz + 1) avIn A hv1 hfree hna hcIn_lt havIn_lt hpop_cIn hdisj_In
              (fun i hci => by
                simp only [cIn, Nat.testBit_or, hbit_1, Bool.or_eq_true, decide_eq_true_eq] at hci
                rcases hci with hc | hiv
                · exact hsub i hc
                · have : i = ⟨v, hvlt⟩ := Fin.ext hiv; rw [this]; exact hAv)
              hcov_In
          · -- Branch 2: `v ∉ A`!
            have hAvF : A ⟨v, hvlt⟩ = false := by cases h' : A ⟨v, hvlt⟩ with | false => rfl | true => exact absurd h' hAv
            have hdisj_Out : (c &&& avOut) = 0 := by
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.zero_testBit]
              by_cases him : i < m
              · rw [havOut_bit i him]
                cases hci : c.testBit i with
                | false => rfl
                | true =>
                  have havi := nat_and_testBit_false av c i (by rw [Nat.and_comm]; exact hdisj) hci
                  simp [havi]
              · have hpow : 2 ^ m ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
                have hc0 : c.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hclt hpow)
                rw [hc0]; rfl
            exact ih c sz avOut A hv.2 hfree hna hclt havOut_lt hpopc hdisj_Out hsub
              (fun i hAi => by
                rcases hcov i hAi with hc | ha
                · left; exact hc
                · right
                  have hiv : i.val ≠ v := fun h => by
                    have : i = ⟨v, hvlt⟩ := Fin.ext h; rw [this, hAvF] at hAi; exact Bool.noConfusion hAi
                  simp [havOut_bit i.val i.isLt, ha, hiv])

/-- Translation-reduced cyclic upper-bound wrapper: shifts any nonempty `A` so `0 ∈ A`,
    then verifies `countFin A ≤ bound` via `verifyZmBound` starting from `chosen = 1`! -/
theorem zm_upper_of_verify (m bound : Nat) (hm : 2 ≤ m) (noAntip : Bool)
    (hcert : verifyZmBound m bound noAntip m 1 1
      ((((1 <<< m) - 1) ^^^ 1) &&&
        (if noAntip && m % 2 == 0 then ((1 <<< m) - 1) ^^^ (1 <<< (m / 2)) else (1 <<< m) - 1)) = true)
    (A : Fin m → Bool)
    (hfree : Prog3APFree (zmGroup m (by omega)) (fun i => A i = true))
    (hna : noAntip = true → m % 2 = 0 → ∀ i : Fin m, A i = true →
      A ⟨(i.val + m / 2) % m, Nat.mod_lt _ (by omega)⟩ = false) :
    countFin A ≤ bound := by
  have hm0 : 0 < m := by omega
  let Z := zmGroup m hm0
  by_cases h0 : countFin A = 0
  · omega
  · obtain ⟨y0, hy0⟩ := countFin_pos_exists A (by omega)
    let shift : Fin m → Fin m := fun x => Z.mul x y0
    let B : Fin m → Bool := fun x => A (shift x)
    have hsh_inj : ∀ a b, shift a = shift b → a = b := fun _ _ h => Z.mul_right_cancel h
    have hsh_surj : ∀ z, ∃ x, shift x = z := fun z =>
      ⟨Z.mul z (Z.inv y0), by dsimp only [shift]; rw [Z.mul_assoc, Z.mul_left_inv, Z.mul_one]⟩
    have hcntB : countFin B = countFin A := countFin_bijection B A shift hsh_inj hsh_surj (fun _ => rfl)
    have hB0 : B ⟨0, hm0⟩ = true := by
      dsimp only [B, shift]; have : Z.mul ⟨0, hm0⟩ y0 = y0 := Z.one_mul y0; rw [this]; exact hy0
    have hBfree : Prog3APFree Z (fun i => B i = true) := by
      intro g h hh h1 h2 h3
      dsimp only [B, shift] at h1 h2 h3
      have hs1 : Z.mul (Z.mul g h) y0 = Z.mul (Z.mul g y0) h := by
        rw [Z.mul_assoc, zmGroup_comm m hm0 h y0, ← Z.mul_assoc]
      have hs2 : Z.mul (Z.mul (Z.mul g h) h) y0 = Z.mul (Z.mul (Z.mul g y0) h) h := by
        rw [Z.mul_assoc, zmGroup_comm m hm0 h y0, ← Z.mul_assoc, hs1]
      rw [hs1] at h2; rw [hs2] at h3
      exact hfree (Z.mul g y0) h hh h1 h2 h3
    have hBna : noAntip = true → m % 2 = 0 → ∀ i : Fin m, B i = true →
        B ⟨(i.val + m / 2) % m, Nat.mod_lt _ hm0⟩ = false := by
      intro hnaT hev i hBi
      dsimp only [B, shift] at hBi ⊢
      have heq_sh : Z.mul ⟨(i.val + m / 2) % m, Nat.mod_lt _ hm0⟩ y0 =
          ⟨((Z.mul i y0).val + m / 2) % m, Nat.mod_lt _ hm0⟩ := by
        apply Fin.ext; dsimp only [Z, zmGroup]
        rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
      rw [heq_sh]; exact hna hnaT hev (Z.mul i y0) hBi
    let full := (1 <<< m) - 1
    let av0 := (full ^^^ 1) &&& (if noAntip && m % 2 == 0 then full ^^^ (1 <<< (m / 2)) else full)
    have hfull_lt : full < 2 ^ m := by
      dsimp only [full]; rw [Nat.shiftLeft_eq, Nat.one_mul]
      have : 0 < 2 ^ m := Nat.pow_pos (by decide); omega
    have h1_lt : (1 : Nat) < 2 ^ m := by
      have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm; omega
    have hav0_lt : av0 < 2 ^ m := by
      dsimp only [av0]
      rw [Nat.and_comm]
      exact Nat.and_lt_two_pow _ (Nat.xor_lt_two_pow hfull_lt h1_lt)
    have hpop1 : popN m 1 = 1 := by
      have haux : ∀ k, 1 ≤ k → popN k 1 = 1 := by
        intro k; induction k with
        | zero => omega
        | succ k ih =>
          intro hk
          cases k with
          | zero => decide
          | succ k =>
            have h0' : (1 : Nat).testBit (k + 1) = false := by
              rw [Nat.testBit_succ]; exact Nat.zero_testBit k
            rw [popN, h0', ih (by omega)]; rfl
      exact haux m (by omega)
    have hfull_bit : ∀ i < m, full.testBit i = true := by
      intro i hi; dsimp only [full]; rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hi
    have hdisj : (1 &&& av0) = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.zero_testBit]
      cases i with
      | zero =>
        have h10 : (1 : Nat).testBit 0 = true := by decide
        dsimp only [av0]
        rw [Nat.testBit_and, Nat.testBit_xor, hfull_bit 0 hm0, h10]; rfl
      | succ k =>
        have h1k : (1 : Nat).testBit (k + 1) = false := by rw [Nat.testBit_succ]; exact Nat.zero_testBit k
        simp [h1k]
    have hsub : ∀ i : Fin m, (1 : Nat).testBit i.val = true → B i = true := by
      intro i hi
      cases hv : i.val with
      | zero => have : i = ⟨0, hm0⟩ := Fin.ext hv; rw [this]; exact hB0
      | succ k =>
        rw [hv, Nat.testBit_succ] at hi
        change (0 : Nat).testBit k = true at hi
        rw [Nat.zero_testBit] at hi; exact Bool.noConfusion hi
    have hcov : ∀ i : Fin m, B i = true → (1 : Nat).testBit i.val = true ∨ av0.testBit i.val = true := by
      intro i hBi
      have hilt := i.isLt
      cases hv : i.val with
      | zero => left; decide
      | succ k =>
        right
        have h1f : (1 : Nat).testBit (k + 1) = false := by rw [Nat.testBit_succ]; exact Nat.zero_testBit k
        have hbit_av : (full ^^^ 1).testBit (k + 1) = true := by
          rw [Nat.testBit_xor, hfull_bit (k + 1) (by omega), h1f]; rfl
        dsimp only [av0]
        rw [Nat.testBit_and, hbit_av, Bool.true_and]
        cases hna_b : noAntip with
        | false => simp [hfull_bit (k + 1) (by omega)]
        | true =>
          cases hm2 : (m % 2 == 0) with
          | false => simp [hfull_bit (k + 1) (by omega)]
          | true =>
            simp only [Bool.and_self, ↓reduceIte, Nat.testBit_xor, hfull_bit (k + 1) (by omega)]
            have hne_half : k + 1 ≠ m / 2 := by
              intro heq
              have hF := hBna hna_b (beq_iff_eq.mp hm2) ⟨0, hm0⟩ hB0
              simp only [Nat.zero_add, Nat.mod_eq_of_lt (show m / 2 < m by omega)] at hF
              have hieq : i = ⟨m / 2, by omega⟩ := Fin.ext (by rw [hv]; omega)
              rw [hieq] at hBi; rw [hBi] at hF; exact Bool.noConfusion hF
            have hsh_f : ((1 <<< (m / 2)) : Nat).testBit (k + 1) = false := by
              rw [Nat.testBit_shiftLeft]
              by_cases hge : m / 2 ≤ k + 1
              · cases hd : k + 1 - m / 2 with
                | zero => omega
                | succ r =>
                  simp only [hge, decide_true, Bool.true_and]
                  rw [Nat.testBit_succ]; exact Nat.zero_testBit r
              · simp [hge]
            rw [hsh_f]; rfl
    rw [← hcntB]
    exact verifyZmBound_sound m bound hm noAntip m 1 1 av0 B hcert hBfree hBna h1_lt hav0_lt hpop1 hdisj hsub hcov

/-- Pure-kernel cyclic certificates for `ℤ_9`, `ℤ_{13}`, `ℤ_{14}`, `ℤ_{14}^{no-antip}`, `ℤ_{15}`! -/
theorem cyclic_certs_pure_kernel :
    verifyZmBound 9  4 false 9  1 1 (((1 <<< 9)  - 1) ^^^ 1) = true ∧
    verifyZmBound 13 4 false 13 1 1 (((1 <<< 13) - 1) ^^^ 1) = true ∧
    verifyZmBound 14 6 false 14 1 1 (((1 <<< 14) - 1) ^^^ 1) = true ∧
    verifyZmBound 14 4 true  14 1 1 ((((1 <<< 14) - 1) ^^^ 1) &&& (((1 <<< 14) - 1) ^^^ (1 <<< 7))) = true ∧
    verifyZmBound 15 4 false 15 1 1 (((1 <<< 15) - 1) ^^^ 1) = true := by
  decide +kernel

theorem r3_Z9_le_4 (A : Fin 9 → Bool) (h : Prog3APFree (zmGroup 9 (by decide)) (fun i => A i = true)) :
    countFin A ≤ 4 :=
  zm_upper_of_verify 9 4 (by decide) false (by simpa using cyclic_certs_pure_kernel.1) A h (fun h' => by cases h')

theorem r3_Z13_le_4 (A : Fin 13 → Bool) (h : Prog3APFree (zmGroup 13 (by decide)) (fun i => A i = true)) :
    countFin A ≤ 4 :=
  zm_upper_of_verify 13 4 (by decide) false (by simpa using cyclic_certs_pure_kernel.2.1) A h (fun h' => by cases h')

theorem r3_Z14_le_6 (A : Fin 14 → Bool) (h : Prog3APFree (zmGroup 14 (by decide)) (fun i => A i = true)) :
    countFin A ≤ 6 :=
  zm_upper_of_verify 14 6 (by decide) false (by simpa using cyclic_certs_pure_kernel.2.2.1) A h (fun h' => by cases h')

theorem r3_Z14_noantip_le_4 (A : Fin 14 → Bool)
    (h : Prog3APFree (zmGroup 14 (by decide)) (fun i => A i = true))
    (hna : NoAntipodal (m := 7) A) :
    countFin A ≤ 4 :=
  zm_upper_of_verify 14 4 (by decide) true (by simpa using cyclic_certs_pure_kernel.2.2.2.1) A h (fun _ _ => hna)

theorem r3_Z15_le_4 (A : Fin 15 → Bool) (h : Prog3APFree (zmGroup 15 (by decide)) (fun i => A i = true)) :
    countFin A ≤ 4 :=
  zm_upper_of_verify 15 4 (by decide) false (by simpa using cyclic_certs_pure_kernel.2.2.2.2) A h (fun h' => by cases h')

/-! ### Part 3: ALL 7 BRAND-NEW NON-ABELIAN GROUPS OF ORDERS `26, 27, 28, 30` (EXACT!) -/

def isZmProgFreeBool (m : Nat) (A : Fin m → Bool) : Bool :=
  (List.finRange m).all fun g =>
    if !A g then true
    else (List.finRange m).all fun h =>
      if (2 * h.val) % m == 0 then true
      else
        let gh : Fin m := ⟨(g.val + h.val) % m, Nat.mod_lt _ (by have := g.isLt; omega)⟩
        let gh2 : Fin m := ⟨(gh.val + h.val) % m, Nat.mod_lt _ (by have := g.isLt; omega)⟩
        !(A gh && A gh2)

theorem progFree_of_isZmProgFreeBool {m : Nat} (hm : 0 < m) (A : Fin m → Bool)
    (h : isZmProgFreeBool m A = true) :
    Prog3APFree (zmGroup m hm) (fun i => A i = true) := by
  intro g h' hh hAg hAgh hAgh2
  unfold isZmProgFreeBool at h
  rw [List.all_eq_true] at h
  have hg := h g (List.mem_finRange g)
  simp only [hAg, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hg
  have hh1 := hg h' (List.mem_finRange h')
  have h2ne : (2 * h'.val) % m ≠ 0 := by
    intro h0; apply hh; apply Fin.ext; dsimp only [zmGroup]
    have h2 : h'.val + h'.val = 2 * h'.val := by omega
    rw [h2]; exact h0
  simp only [beq_iff_eq, h2ne, ↓reduceIte, Bool.not_eq_true', Bool.and_eq_false_iff] at hh1
  rcases hh1 with h1 | h2
  · change A ⟨(g.val + h'.val) % m, Nat.mod_lt _ hm⟩ = true at hAgh
    rw [hAgh] at h1; exact Bool.noConfusion h1
  · change A ⟨((g.val + h'.val) % m + h'.val) % m, Nat.mod_lt _ hm⟩ = true at hAgh2
    rw [hAgh2] at h2; exact Bool.noConfusion h2

theorem dihedral_odd_eq_nc_le_one_plus_r3 (m : Nat) (hm : 3 ≤ m) (hodd : m % 2 = 1)
    (B : Nat) (hZm : ∀ S : Fin m → Bool, Prog3APFree (zmGroup m (by omega)) (fun i => S i = true) → countFin S ≤ B)
    (A : Bool × Fin m → Bool) (hA : Eq3APFreeNonConst (dihedralGroup m (by omega)) (fun x => A x = true)) :
    countBoolFin A ≤ 1 + B := by
  have hm0 : 0 < m := by omega
  let D := dihedralGroup m hm0
  let Z := zmGroup m hm0
  have hinv_all : ∀ x : Bool × Fin m, (x.1 = true ∨ x = (false, ⟨0, hm0⟩)) → D.mul x x = D.one := by
    rintro ⟨sx, rx⟩ (rfl | h0)
    · apply Prod.ext; rfl; apply Fin.ext; dsimp only [D, dihedralGroup]
      have hsub : rx.val + m - rx.val = m := by omega
      rw [hsub, Nat.mod_self]
    · rw [h0]; apply Prod.ext; rfl; apply Fin.ext; dsimp only [D, dihedralGroup]; simp
  have hR_le1 : countFin (fun i : Fin m => A (true, i)) ≤ 1 := by
    by_cases hex : ∃ r0 : Fin m, A (true, r0) = true
    · rcases hex with ⟨r0, hr0⟩
      have hsub : ∀ i ∈ (List.finRange m).filter (fun i => A (true, i)), i ∈ [r0] := by
        intro i hi
        have heq := eq_nonconst_at_most_one_involution D _ hA (true, i) (true, r0)
          (hinv_all _ (Or.inl rfl)) (hinv_all _ (Or.inl rfl)) (List.mem_filter.mp hi).2 hr0
        have hr : i = r0 := congrArg Prod.snd heq
        simp [hr]
      have h1 := list_nodup_len_le (list_nodup_filter _ (List.nodup_finRange m)) hsub
      exact h1
    · have h0 : countFin (fun i : Fin m => A (true, i)) = 0 := by
        unfold countFin
        cases hf : (List.finRange m).filter (fun i => A (true, i)) with
        | nil => rfl
        | cons a _ =>
          have hm' : a ∈ (List.finRange m).filter (fun i => A (true, i)) := by rw [hf]; exact List.mem_cons_self ..
          exfalso; exact hex ⟨a, (List.mem_filter.mp hm').2⟩
      omega
  have hT_free : Prog3APFree Z (fun i => A (false, i) = true) := by
    intro g h hh h1 h2 h3
    have hne : ¬ (g = Z.mul g h ∧ Z.mul g h = Z.mul (Z.mul g h) h) := by
      rintro ⟨hgh, _⟩
      have hh0 : h = Z.one := Z.mul_left_cancel (by rw [Z.mul_one]; exact hgh.symm)
      apply hh; rw [hh0, Z.mul_one]
    have heq : D.mul (false, g) (false, Z.mul (Z.mul g h) h) = D.mul (false, Z.mul g h) (false, Z.mul g h) := by
      apply Prod.ext; rfl
      change Z.mul g (Z.mul (Z.mul g h) h) = Z.mul (Z.mul g h) (Z.mul g h)
      rw [← Z.mul_assoc g (Z.mul g h) h, zmGroup_comm m hm0 g (Z.mul g h), Z.mul_assoc]
    exact hA (false, g) (false, Z.mul g h) (false, Z.mul (Z.mul g h) h)
      (fun h' => hne ⟨congrArg Prod.snd h'.1, congrArg Prod.snd h'.2⟩) heq h1 h2 h3
  have hT_leB : countFin (fun i : Fin m => A (false, i)) ≤ B := hZm _ hT_free
  unfold countBoolFin; omega

/-- **GROUP 1 (`D_{26}`, `|G| = 26` — EXACT `prog = 8, eq_dist = 14, eq_nc = 5`):** -/
theorem exact_D26 :
    let D26 := dihedralGroup 13 (by decide)
    (∃ W : Bool × Fin 13 → Bool, countBoolFin W = 8 ∧ Prog3APFree D26 (fun x => W x = true)) ∧
    (∀ A : Bool × Fin 13 → Bool, Prog3APFree D26 (fun x => A x = true) → countBoolFin A ≤ 8) ∧
    (∃ W : Bool × Fin 13 → Bool, countBoolFin W = 14 ∧ Eq3APFreeDistinct D26 (fun x => W x = true)) ∧
    (∀ A : Bool × Fin 13 → Bool, Eq3APFreeDistinct D26 (fun x => A x = true) → countBoolFin A ≤ 14) ∧
    (∃ W : Bool × Fin 13 → Bool, countBoolFin W = 5 ∧ Eq3APFreeNonConst D26 (fun x => W x = true)) ∧
    (∀ A : Bool × Fin 13 → Bool, Eq3APFreeNonConst D26 (fun x => A x = true) → countBoolFin A ≤ 5) := by
  intro D26
  let wZ13 : Fin 13 → Bool := fun i => i.val == 0 || i.val == 1 || i.val == 3 || i.val == 4
  have hwZ13_free : Prog3APFree (zmGroup 13 (by decide)) (fun i => wZ13 i = true) :=
    progFree_of_isZmProgFreeBool (by decide) wZ13 (by decide +kernel)
  have hodd13 := dihedral_odd_eq3ap_exact_all_m 13 (by decide) (by decide)
  let wNC : Bool × Fin 13 → Bool := fun x =>
    if x.1 then x.2.val == 0 else (x.2.val == 1 || x.2.val == 2 || x.2.val == 4 || x.2.val == 5)
  have hwNC_free : Eq3APFreeNonConst D26 (fun x => wNC x = true) := by
    let L : List (Bool × Fin 13) :=
      [(true, ⟨0, by decide⟩), (false, ⟨1, by decide⟩), (false, ⟨2, by decide⟩),
       (false, ⟨4, by decide⟩), (false, ⟨5, by decide⟩)]
    have hmem : ∀ u : Bool × Fin 13, wNC u = true → u ∈ L := by
      rintro ⟨s, ⟨v, hv⟩⟩ hw
      cases s with
      | false =>
        simp only [wNC, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hw
        rcases hw with ((rfl | rfl) | rfl) | rfl <;> simp [L]
      | true =>
        simp only [wNC, ↓reduceIte, beq_iff_eq] at hw
        subst hw; simp [L]
    have hL_ok : L.all (fun x => L.all (fun y => L.all (fun z =>
        if x == y && y == z then true else D26.mul x z != D26.mul y y))) = true := by decide +kernel
    intro x y z hnc heq hx hy hz
    have h3 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hL_ok x (hmem x hx)) y (hmem y hy)) z (hmem z hz)
    have hne_b : (x == y && y == z) = false := by
      cases hb : (x == y && y == z)
      · rfl
      · simp only [Bool.and_eq_true, beq_iff_eq] at hb; exact absurd hb hnc
    simp only [hne_b, Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at h3; exact h3 heq
  refine ⟨⟨fun x => wZ13 x.2, by decide +kernel, (dihedral_prog3ap_doubling 13 (by decide) _).mpr ⟨hwZ13_free, hwZ13_free⟩⟩,
          fun A hA => ?_,
          ⟨_, hodd13.1.1, hodd13.1.2⟩,
          fun A hA => (hodd13.2 A hA).1,
          ⟨wNC, by decide +kernel, hwNC_free⟩,
          dihedral_odd_eq_nc_le_one_plus_r3 13 (by decide) (by decide) 4 r3_Z13_le_4⟩
  have ⟨h1, h2⟩ := (dihedral_prog3ap_doubling 13 (by decide) A).mp hA
  have c1 := r3_Z13_le_4 _ h1; have c2 := r3_Z13_le_4 _ h2; unfold countBoolFin; omega

/-- **GROUP 2 (`D_{28}`, `|G| = 28` — EXACT `prog = 12, eq_dist = 16`):** -/
theorem exact_D28 :
    let D28 := dihedralGroup 14 (by decide)
    (∃ W : Bool × Fin 14 → Bool, countBoolFin W = 12 ∧ Prog3APFree D28 (fun x => W x = true)) ∧
    (∀ A : Bool × Fin 14 → Bool, Prog3APFree D28 (fun x => A x = true) → countBoolFin A ≤ 12) ∧
    (∃ W : Bool × Fin 14 → Bool, countBoolFin W = 16 ∧ Eq3APFreeDistinct D28 (fun x => W x = true)) ∧
    (∀ A : Bool × Fin 14 → Bool, Eq3APFreeDistinct D28 (fun x => A x = true) → countBoolFin A ≤ 16) := by
  intro D28
  let wZ14 : Fin 14 → Bool := fun i =>
    i.val == 0 || i.val == 1 || i.val == 3 || i.val == 7 || i.val == 8 || i.val == 10
  have hwZ14_free : Prog3APFree (zmGroup 14 (by decide)) (fun i => wZ14 i = true) :=
    progFree_of_isZmProgFreeBool (by decide) wZ14 (by decide +kernel)
  have hev14 := dihedral_even_eq3ap_exact_all_m 14 (by decide) (by decide)
  refine ⟨⟨fun x => wZ14 x.2, by decide +kernel, (dihedral_prog3ap_doubling 14 (by decide) _).mpr ⟨hwZ14_free, hwZ14_free⟩⟩,
          fun A hA => ?_,
          ⟨_, hev14.1.1, hev14.1.2⟩,
          fun A hA => (hev14.2 A hA).1⟩
  have ⟨h1, h2⟩ := (dihedral_prog3ap_doubling 14 (by decide) A).mp hA
  have c1 := r3_Z14_le_6 _ h1; have c2 := r3_Z14_le_6 _ h2; unfold countBoolFin; omega

/-- **GROUP 3 (`Dic_{28}`, `|G| = 28` — EXACT `prog = 8, eq_dist = 14`, `+6` STRICT SEPARATION!):** -/
theorem exact_Dic28 :
    let G := dicyclicGroup 7 (by decide)
    (∃ W : Bool × Fin 14 → Bool, countBoolFin W = 8 ∧ Prog3APFree G (fun x => W x = true)) ∧
    (∀ A : Bool × Fin 14 → Bool, Prog3APFree G (fun x => A x = true) → countBoolFin A ≤ 8) ∧
    (∃ W : Bool × Fin 14 → Bool, countBoolFin W = 14 ∧ Eq3APFreeDistinct G (fun x => W x = true)) ∧
    (∀ A : Bool × Fin 14 → Bool, Eq3APFreeDistinct G (fun x => A x = true) → countBoolFin A ≤ 14) := by
  intro G
  let wNA : Fin 14 → Bool := fun i => i.val == 0 || i.val == 1 || i.val == 3 || i.val == 4
  have hwNA_free : Prog3APFree (zmGroup 14 (by decide)) (fun i => wNA i = true) :=
    progFree_of_isZmProgFreeBool (by decide) wNA (by decide +kernel)
  have hwNA_noantip : NoAntipodal (m := 7) wNA := by
    intro i hi
    have hchk : ∀ j : Fin 14, wNA j = true → wNA ⟨(j.val + 7) % 14, Nat.mod_lt _ (by decide)⟩ = false := by decide +kernel
    exact hchk i hi
  have hdic_eq := dicyclic_odd_eq3ap_exact_all_m 7 (by decide) (by decide)
  refine ⟨⟨fun x => wNA x.2, by decide +kernel,
           (dicyclic_prog3ap_exact_all_m 7 (by decide) _).mpr ⟨hwNA_free, hwNA_free, fun _ => hwNA_noantip, fun _ => hwNA_noantip⟩⟩,
          fun A hA => ?_,
          ⟨_, hdic_eq.1.1, hdic_eq.1.2⟩,
          fun A hA => (hdic_eq.2 A hA).1⟩
  have ⟨h0, h1, hno0, hno1⟩ := (dicyclic_prog3ap_exact_all_m 7 (by decide) A).mp hA
  unfold countBoolFin
  by_cases hc0 : countFin (fun i => A (false, i)) = 0
  · have := r3_Z14_le_6 _ h1; omega
  · by_cases hc1 : countFin (fun i => A (true, i)) = 0
    · have := r3_Z14_le_6 _ h0; omega
    · have hex0 := countFin_pos_exists (fun i => A (false, i)) (by omega)
      have hex1 := countFin_pos_exists (fun i => A (true, i)) (by omega)
      have b0 := r3_Z14_noantip_le_4 _ h0 (hno0 hex1)
      have b1 := r3_Z14_noantip_le_4 _ h1 (hno1 hex0)
      omega

/-- **GROUP 4 (`D_{30}`, `|G| = 30` — EXACT `prog = 8, eq_dist = 16, eq_nc = 5`, `+8` STRICT SEPARATION!):** -/
theorem exact_D30 :
    let D30 := dihedralGroup 15 (by decide)
    (∃ W : Bool × Fin 15 → Bool, countBoolFin W = 8 ∧ Prog3APFree D30 (fun x => W x = true)) ∧
    (∀ A : Bool × Fin 15 → Bool, Prog3APFree D30 (fun x => A x = true) → countBoolFin A ≤ 8) ∧
    (∃ W : Bool × Fin 15 → Bool, countBoolFin W = 16 ∧ Eq3APFreeDistinct D30 (fun x => W x = true)) ∧
    (∀ A : Bool × Fin 15 → Bool, Eq3APFreeDistinct D30 (fun x => A x = true) → countBoolFin A ≤ 16) ∧
    (∃ W : Bool × Fin 15 → Bool, countBoolFin W = 5 ∧ Eq3APFreeNonConst D30 (fun x => W x = true)) ∧
    (∀ A : Bool × Fin 15 → Bool, Eq3APFreeNonConst D30 (fun x => A x = true) → countBoolFin A ≤ 5) := by
  intro D30
  let wZ15 : Fin 15 → Bool := fun i => i.val == 0 || i.val == 1 || i.val == 3 || i.val == 4
  have hwZ15_free : Prog3APFree (zmGroup 15 (by decide)) (fun i => wZ15 i = true) :=
    progFree_of_isZmProgFreeBool (by decide) wZ15 (by decide +kernel)
  have hodd15 := dihedral_odd_eq3ap_exact_all_m 15 (by decide) (by decide)
  let wNC : Bool × Fin 15 → Bool := fun x =>
    if x.1 then x.2.val == 0 else (x.2.val == 1 || x.2.val == 2 || x.2.val == 4 || x.2.val == 5)
  have hwNC_free : Eq3APFreeNonConst D30 (fun x => wNC x = true) := by
    let L : List (Bool × Fin 15) :=
      [(true, ⟨0, by decide⟩), (false, ⟨1, by decide⟩), (false, ⟨2, by decide⟩),
       (false, ⟨4, by decide⟩), (false, ⟨5, by decide⟩)]
    have hmem : ∀ u : Bool × Fin 15, wNC u = true → u ∈ L := by
      rintro ⟨s, ⟨v, hv⟩⟩ hw
      cases s with
      | false =>
        simp only [wNC, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hw
        rcases hw with ((rfl | rfl) | rfl) | rfl <;> simp [L]
      | true =>
        simp only [wNC, ↓reduceIte, beq_iff_eq] at hw
        subst hw; simp [L]
    have hL_ok : L.all (fun x => L.all (fun y => L.all (fun z =>
        if x == y && y == z then true else D30.mul x z != D30.mul y y))) = true := by decide +kernel
    intro x y z hnc heq hx hy hz
    have h3 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hL_ok x (hmem x hx)) y (hmem y hy)) z (hmem z hz)
    have hne_b : (x == y && y == z) = false := by
      cases hb : (x == y && y == z)
      · rfl
      · simp only [Bool.and_eq_true, beq_iff_eq] at hb; exact absurd hb hnc
    simp only [hne_b, Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at h3; exact h3 heq
  refine ⟨⟨fun x => wZ15 x.2, by decide +kernel, (dihedral_prog3ap_doubling 15 (by decide) _).mpr ⟨hwZ15_free, hwZ15_free⟩⟩,
          fun A hA => ?_,
          ⟨_, hodd15.1.1, hodd15.1.2⟩,
          fun A hA => (hodd15.2 A hA).1,
          ⟨wNC, by decide +kernel, hwNC_free⟩,
          dihedral_odd_eq_nc_le_one_plus_r3 15 (by decide) (by decide) 4 r3_Z15_le_4⟩
  have ⟨h1, h2⟩ := (dihedral_prog3ap_doubling 15 (by decide) A).mp hA
  have c1 := r3_Z15_le_4 _ h1; have c2 := r3_Z15_le_4 _ h2; unfold countBoolFin; omega

theorem r3_Z5xZ3_le_4 (A : Fin 5 × Fin 3 → Bool)
    (h : Prog3APFree (prodGroup (zmGroup 5 (by decide)) (zmGroup 3 (by decide))) (fun p => A p = true)) :
    ((List.finRange 5).map fun a => countFin (fun b : Fin 3 => A (a, b))).sum ≤ 4 := by
  let B : Fin 15 → Bool := fun x => A (⟨x.val % 5, Nat.mod_lt _ (by decide)⟩, ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩)
  have hBfree : Prog3APFree (zmGroup 15 (by decide)) (fun x => B x = true) := by
    intro g step hstep h1 h2 h3
    let pg : Fin 5 × Fin 3 := (⟨g.val % 5, Nat.mod_lt _ (by decide)⟩, ⟨g.val % 3, Nat.mod_lt _ (by decide)⟩)
    let ph : Fin 5 × Fin 3 := (⟨step.val % 5, Nat.mod_lt _ (by decide)⟩, ⟨step.val % 3, Nat.mod_lt _ (by decide)⟩)
    have hph : (prodGroup (zmGroup 5 (by decide)) (zmGroup 3 (by decide))).mul ph ph ≠
               (prodGroup (zmGroup 5 (by decide)) (zmGroup 3 (by decide))).one := by
      intro heq; apply hstep
      have h5 := congrArg (fun p => p.1.val) heq
      have h3' := congrArg (fun p => p.2.val) heq
      dsimp only [prodGroup, zmGroup, ph] at h5 h3'
      apply Fin.ext; dsimp only [zmGroup]; have := step.isLt; omega
    have hs1 : (prodGroup (zmGroup 5 (by decide)) (zmGroup 3 (by decide))).mul pg ph =
        (⟨((zmGroup 15 (by decide)).mul g step).val % 5, Nat.mod_lt _ (by decide)⟩,
         ⟨((zmGroup 15 (by decide)).mul g step).val % 3, Nat.mod_lt _ (by decide)⟩) := by
      apply Prod.ext <;> (apply Fin.ext; dsimp only [prodGroup, zmGroup, pg, ph]; have := g.isLt; have := step.isLt; omega)
    have hs2 : (prodGroup (zmGroup 5 (by decide)) (zmGroup 3 (by decide))).mul
        ((prodGroup (zmGroup 5 (by decide)) (zmGroup 3 (by decide))).mul pg ph) ph =
        (⟨((zmGroup 15 (by decide)).mul ((zmGroup 15 (by decide)).mul g step) step).val % 5, Nat.mod_lt _ (by decide)⟩,
         ⟨((zmGroup 15 (by decide)).mul ((zmGroup 15 (by decide)).mul g step) step).val % 3, Nat.mod_lt _ (by decide)⟩) := by
      rw [hs1]; apply Prod.ext <;> (apply Fin.ext; dsimp only [prodGroup, zmGroup, ph]; have := g.isLt; have := step.isLt; omega)
    exact h pg ph hph h1 (by rw [hs1]; exact h2) (by rw [hs2]; exact h3)
  have hB4 := r3_Z15_le_4 B hBfree
  have heq_cnt : ((List.finRange 5).map fun a => countFin (fun b : Fin 3 => A (a, b))).sum = countFin B := by
    unfold countFin B
    have hsum15 : ∀ (f : Fin 5 × Fin 3 → Nat),
        ((List.finRange 5).map fun a => ((List.finRange 3).map fun b => f (a, b)).sum).sum =
        ((List.finRange 15).map fun x => f (⟨x.val % 5, Nat.mod_lt _ (by decide)⟩, ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩)).sum := by
      intro f
      simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                 Fin.val_zero, Fin.val_succ]
      change f (⟨0, by decide⟩, ⟨0, by decide⟩) + (f (⟨0, by decide⟩, ⟨1, by decide⟩) + (f (⟨0, by decide⟩, ⟨2, by decide⟩) + 0)) +
        (f (⟨1, by decide⟩, ⟨0, by decide⟩) + (f (⟨1, by decide⟩, ⟨1, by decide⟩) + (f (⟨1, by decide⟩, ⟨2, by decide⟩) + 0)) +
        (f (⟨2, by decide⟩, ⟨0, by decide⟩) + (f (⟨2, by decide⟩, ⟨1, by decide⟩) + (f (⟨2, by decide⟩, ⟨2, by decide⟩) + 0)) +
        (f (⟨3, by decide⟩, ⟨0, by decide⟩) + (f (⟨3, by decide⟩, ⟨1, by decide⟩) + (f (⟨3, by decide⟩, ⟨2, by decide⟩) + 0)) +
        (f (⟨4, by decide⟩, ⟨0, by decide⟩) + (f (⟨4, by decide⟩, ⟨1, by decide⟩) + (f (⟨4, by decide⟩, ⟨2, by decide⟩) + 0)) + 0)))) =
        f (⟨0, by decide⟩, ⟨0, by decide⟩) + (f (⟨1, by decide⟩, ⟨1, by decide⟩) + (f (⟨2, by decide⟩, ⟨2, by decide⟩) +
        (f (⟨3, by decide⟩, ⟨0, by decide⟩) + (f (⟨4, by decide⟩, ⟨1, by decide⟩) + (f (⟨0, by decide⟩, ⟨2, by decide⟩) +
        (f (⟨1, by decide⟩, ⟨0, by decide⟩) + (f (⟨2, by decide⟩, ⟨1, by decide⟩) + (f (⟨3, by decide⟩, ⟨2, by decide⟩) +
        (f (⟨4, by decide⟩, ⟨0, by decide⟩) + (f (⟨0, by decide⟩, ⟨1, by decide⟩) + (f (⟨1, by decide⟩, ⟨2, by decide⟩) +
        (f (⟨2, by decide⟩, ⟨0, by decide⟩) + (f (⟨3, by decide⟩, ⟨1, by decide⟩) + (f (⟨4, by decide⟩, ⟨2, by decide⟩) + 0))))))))))))))
      omega
    have hfilt : ∀ {n : Nat} (P : Fin n → Bool),
        ((List.finRange n).filter P).length = ((List.finRange n).map fun i => if P i then 1 else 0).sum := by
      intro n P
      have haux : ∀ (L : List (Fin n)), (L.filter P).length = (L.map fun i => if P i then 1 else 0).sum := by
        intro L; induction L with
        | nil => simp
        | cons x xs ih =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          cases P x <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, ih] <;> omega
      exact haux (List.finRange n)
    simp only [hfilt]; exact hsum15 (fun p => if A p then 1 else 0)
  omega

/-- Generic finite double-sum exchange over `List.finRange n` and `List.finRange m`. -/
theorem sum_fin_swap {n m : Nat} (f : Fin n → Fin m → Nat) :
    ((List.finRange n).map fun i => ((List.finRange m).map fun j => f i j).sum).sum =
    ((List.finRange m).map fun j => ((List.finRange n).map fun i => f i j).sum).sum := by
  have hgen : ∀ (L1 : List (Fin n)) (L2 : List (Fin m)),
      (L1.map fun i => (L2.map fun j => f i j).sum).sum =
      (L2.map fun j => (L1.map fun i => f i j).sum).sum := by
    intro L1
    induction L1 with
    | nil =>
      intro L2; simp only [List.map_nil, List.sum_nil]
      induction L2 with
      | nil => rfl
      | cons b bs ih => rw [List.map_cons, List.sum_cons, Nat.zero_add, ← ih]
    | cons a as ih =>
      intro L2
      simp only [List.map_cons, List.sum_cons, ih L2]
      have hadd : ∀ (L : List (Fin m)) (g h : Fin m → Nat),
          (L.map fun j => g j + h j).sum = (L.map g).sum + (L.map h).sum := by
        intro L g h; induction L with | nil => simp | cons x xs ihx => simp only [List.map_cons, List.sum_cons, ihx]; omega
      exact (hadd L2 (fun j => f a j) (fun j => (as.map fun i => f i j).sum)).symm
  exact hgen (List.finRange n) (List.finRange m)

theorem countFin_eq_sum_ite {n : Nat} (P : Fin n → Bool) :
    countFin P = ((List.finRange n).map fun i => if P i then 1 else 0).sum := by
  unfold countFin
  have haux : ∀ (L : List (Fin n)), (L.filter P).length = (L.map fun i => if P i then 1 else 0).sum := by
    intro L; induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases P x <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, ih] <;> omega
  exact haux (List.finRange n)

theorem countFin_swap {n m : Nat} (P : Fin n → Fin m → Bool) :
    ((List.finRange n).map fun i => countFin (fun j => P i j)).sum =
    ((List.finRange m).map fun j => countFin (fun i => P i j)).sum := by
  simp only [countFin_eq_sum_ite]
  exact sum_fin_swap (fun i j => if P i j then 1 else 0)

/-- **GROUP 5 (`C_5 × S_3`, `|G| = 30` — EXACT `prog = 8, eq_dist = 10`, `+2` STRICT SEPARATION!):** -/
theorem exact_C5_x_S3 :
    let G := prodGroup (zmGroup 5 (by decide)) (dihedralGroup 3 (by decide))
    (∃ W : Fin 5 × (Bool × Fin 3) → Bool, countFinBoolFin W = 8 ∧ Prog3APFree G (fun x => W x = true)) ∧
    (∀ A : Fin 5 × (Bool × Fin 3) → Bool, Prog3APFree G (fun x => A x = true) → countFinBoolFin A ≤ 8) ∧
    (∃ W : Fin 5 × (Bool × Fin 3) → Bool, countFinBoolFin W = 10 ∧ Eq3APFreeDistinct G (fun x => W x = true)) ∧
    (∀ A : Fin 5 × (Bool × Fin 3) → Bool, Eq3APFreeDistinct G (fun x => A x = true) → countFinBoolFin A ≤ 10) := by
  intro G
  let wP : Fin 5 × (Bool × Fin 3) → Bool := fun p => (p.1.val == 0 || p.1.val == 1) && (p.2.2.val == 0 || p.2.2.val == 1)
  have hwP_free : Prog3APFree G (fun x => wP x = true) := by
    let L : List (Fin 5 × (Bool × Fin 3)) :=
      ((List.finRange 5).flatMap fun a =>
        ([false, true] : List Bool).flatMap fun s =>
          (List.finRange 3).map fun r => (a, (s, r))).filter wP
    have hmem : ∀ u, wP u = true → u ∈ L := by
      rintro ⟨a, s, r⟩ hw; refine List.mem_filter.mpr ⟨?_, hw⟩
      refine List.mem_flatMap.mpr ⟨a, List.mem_finRange a, List.mem_flatMap.mpr ⟨s, by cases s <;> simp,
        List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩⟩⟩
    have hok : L.all (fun g => L.all (fun x =>
        let h := G.mul (G.inv g) x
        if G.mul h h == G.one then true else !wP (G.mul x h))) = true := by decide +kernel
    intro g h hh h1 h2 h3
    have hsub1 := List.all_eq_true.mp (List.all_eq_true.mp hok g (hmem g h1)) (G.mul g h) (hmem _ h2)
    have hrec : G.mul (G.inv g) (G.mul g h) = h := by rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]
    simp only [hrec, beq_iff_eq, hh, ↓reduceIte, Bool.not_eq_true'] at hsub1
    rw [h3] at hsub1; exact Bool.noConfusion hsub1
  let wE : Fin 5 × (Bool × Fin 3) → Bool := fun p =>
    if p.2.1 then (p.1.val == 2 || p.1.val == 4)
    else (p.1.val == 0 || p.1.val == 1) && (p.2.2.val == 0 || p.2.2.val == 1)
  have hwE_free : Eq3APFreeDistinct G (fun x => wE x = true) := by
    let L : List (Nat × Bool × Nat) :=
      [(0, false, 0), (0, false, 1), (1, false, 0), (1, false, 1),
       (2, true, 0), (2, true, 1), (2, true, 2),
       (4, true, 0), (4, true, 1), (4, true, 2)]
    have hmem : ∀ u : Fin 5 × (Bool × Fin 3), wE u = true → (u.1.val, u.2.1, u.2.2.val) ∈ L := by
      rintro ⟨⟨a, ha⟩, s, ⟨r, hr⟩⟩ hw
      cases s with
      | true =>
        simp only [wE, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hw
        have hrc : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases hw with rfl | rfl <;> rcases hrc with rfl | rfl | rfl <;> simp [L]
      | false =>
        simp only [wE, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hw
        rcases hw.1 with rfl | rfl <;> rcases hw.2 with rfl | rfl <;> simp [L]
    let mul53 : (Nat × Bool × Nat) → (Nat × Bool × Nat) → (Nat × Bool × Nat) := fun u v =>
      ((u.1 + v.1) % 5, boolXor u.2.1 v.2.1,
       match u.2.1 with | false => (u.2.2 + v.2.2) % 3 | true => (u.2.2 + 3 - v.2.2) % 3)
    have hok : L.all (fun x => L.all (fun y => L.all (fun z =>
        if x == y || x == z || y == z then true else mul53 x z != mul53 y y))) = true := by decide +kernel
    intro x y z hxy hxz hyz heq hx hy hz
    let tx := (x.1.val, x.2.1, x.2.2.val)
    let ty := (y.1.val, y.2.1, y.2.2.val)
    let tz := (z.1.val, z.2.1, z.2.2.val)
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hok tx (hmem x hx)) ty (hmem y hy)) tz (hmem z hz)
    have hne_t : ∀ (u v : Fin 5 × (Bool × Fin 3)), u ≠ v → (u.1.val, u.2.1, u.2.2.val) ≠ (v.1.val, v.2.1, v.2.2.val) := by
      intro u v huv he; apply huv
      exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Prod.ext (congrArg (fun p => p.2.1) he) (Fin.ext (congrArg (fun p => p.2.2) he)))
    have hf : (tx == ty || tx == tz || ty == tz) = false := by
      cases hb : (tx == ty || tx == tz || ty == tz)
      · rfl
      · simp only [Bool.or_eq_true, beq_iff_eq] at hb
        rcases hb with (h | h) | h
        · exact absurd h (hne_t x y hxy)
        · exact absurd h (hne_t x z hxz)
        · exact absurd h (hne_t y z hyz)
    simp only [hf, Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at h1
    apply h1
    have hm_proj : ∀ u v : Fin 5 × (Bool × Fin 3),
        mul53 (u.1.val, u.2.1, u.2.2.val) (v.1.val, v.2.1, v.2.2.val) =
        ((G.mul u v).1.val, (G.mul u v).2.1, (G.mul u v).2.2.val) := by
      rintro ⟨a, su, ru⟩ ⟨b, sv, rv⟩; cases su <;> rfl
    rw [hm_proj x z, hm_proj y y, heq]
  have hsplit : ∀ A : Fin 5 × (Bool × Fin 3) → Bool,
      countFinBoolFin A =
        ((List.finRange 5).map fun a => countFin (fun r : Fin 3 => A (a, (false, r)))).sum +
        ((List.finRange 5).map fun a => countFin (fun r : Fin 3 => A (a, (true, r)))).sum := by
    intro A; unfold countFinBoolFin countBoolFin
    have hadd : ∀ (L : List (Fin 5)) (f g : Fin 5 → Nat),
        (L.map fun a => f a + g a).sum = (L.map f).sum + (L.map g).sum := by
      intro L f g; induction L with | nil => simp | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; omega
    exact hadd (List.finRange 5) _ _
  refine ⟨⟨wP, by decide +kernel, hwP_free⟩, fun A hA => ?_, ⟨wE, by decide +kernel, hwE_free⟩, fun A hA => ?_⟩
  · rw [hsplit A]
    have hF : Prog3APFree (prodGroup (zmGroup 5 (by decide)) (zmGroup 3 (by decide)))
        (fun p => A (p.1, (false, p.2)) = true) := by
      rintro ⟨a, r⟩ ⟨da, dr⟩ hh h1 h2 h3
      exact hA (a, (false, r)) (da, (false, dr))
        (fun heq => hh (Prod.ext (show (zmGroup 5 (by decide)).mul da da = (zmGroup 5 (by decide)).one from congrArg Prod.fst heq)
                                 (show (zmGroup 3 (by decide)).mul dr dr = (zmGroup 3 (by decide)).one from congrArg (fun p => p.2.2) heq))) h1 h2 h3
    have hT : Prog3APFree (prodGroup (zmGroup 5 (by decide)) (zmGroup 3 (by decide)))
        (fun p => A (p.1, (true, p.2)) = true) := by
      rintro ⟨a, r⟩ ⟨da, dr⟩ hh h1 h2 h3
      let dr' := (zmGroup 3 (by decide)).inv dr
      have hhd : G.mul (da, (false, dr')) (da, (false, dr')) ≠ G.one := by
        intro heq; apply hh
        have h1' : (zmGroup 5 (by decide)).mul da da = (zmGroup 5 (by decide)).one := congrArg Prod.fst heq
        have h2' : (zmGroup 3 (by decide)).mul dr' dr' = (zmGroup 3 (by decide)).one := congrArg (fun p => p.2.2) heq
        have hdr : (zmGroup 3 (by decide)).mul dr dr = (zmGroup 3 (by decide)).one := by
          have : (zmGroup 3 (by decide)).mul ((zmGroup 3 (by decide)).mul dr dr)
              ((zmGroup 3 (by decide)).mul dr' dr') = (zmGroup 3 (by decide)).one := by
            rw [(zmGroup 3 (by decide)).mul_assoc, ← (zmGroup 3 (by decide)).mul_assoc dr dr' dr',
                (zmGroup 3 (by decide)).mul_right_inv, (zmGroup 3 (by decide)).one_mul,
                (zmGroup 3 (by decide)).mul_right_inv]
          rw [h2', (zmGroup 3 (by decide)).mul_one] at this; exact this
        exact Prod.ext h1' hdr
      have hs1 : G.mul (a, (true, r)) (da, (false, dr')) = ((zmGroup 5 (by decide)).mul a da, (true, (zmGroup 3 (by decide)).mul r dr)) := by
        apply Prod.ext; rfl; apply Prod.ext; rfl; apply Fin.ext
        dsimp only [G, prodGroup, dihedralGroup, zmGroup, dr']
        rcases dr with ⟨dv, hdv⟩; rcases r with ⟨rv, hrv⟩
        have : dv = 0 ∨ dv = 1 ∨ dv = 2 := by omega
        rcases this with rfl | rfl | rfl <;> omega
      have hs2 : G.mul (G.mul (a, (true, r)) (da, (false, dr'))) (da, (false, dr')) =
          ((zmGroup 5 (by decide)).mul ((zmGroup 5 (by decide)).mul a da) da,
           (true, (zmGroup 3 (by decide)).mul ((zmGroup 3 (by decide)).mul r dr) dr)) := by
        rw [hs1]; apply Prod.ext; rfl; apply Prod.ext; rfl; apply Fin.ext
        dsimp only [G, prodGroup, dihedralGroup, zmGroup, dr']
        rcases dr with ⟨dv, hdv⟩; rcases r with ⟨rv, hrv⟩
        have : dv = 0 ∨ dv = 1 ∨ dv = 2 := by omega
        rcases this with rfl | rfl | rfl <;> omega
      exact hA (a, (true, r)) (da, (false, dr')) hhd h1 (by rw [hs1]; exact h2) (by rw [hs2]; exact h3)
    have bF := r3_Z5xZ3_le_4 _ hF; have bT := r3_Z5xZ3_le_4 _ hT
    dsimp only at bF bT; omega
  · rw [hsplit A]
    have hF : Prog3APFree (prodGroup (zmGroup 5 (by decide)) (zmGroup 3 (by decide)))
        (fun p => A (p.1, (false, p.2)) = true) := by
      let Z5 := zmGroup 5 (by decide)
      let Z3 := zmGroup 3 (by decide)
      rintro ⟨a, r⟩ ⟨da, dr⟩ hh h1 h2 h3
      have hne1 : (a, (false, r)) ≠ (Z5.mul a da, (false, Z3.mul r dr)) := by
        intro heq; apply hh
        have hda : da = Z5.one := Z5.mul_left_cancel (a := a) (by rw [Z5.mul_one]; exact (congrArg Prod.fst heq).symm)
        have hdr : dr = Z3.one := Z3.mul_left_cancel (a := r) (by rw [Z3.mul_one]; exact (congrArg (fun p => p.2.2) heq).symm)
        subst hda; subst hdr; rfl
      have hne2 : (a, (false, r)) ≠ (Z5.mul (Z5.mul a da) da, (false, Z3.mul (Z3.mul r dr) dr)) := by
        intro heq; apply hh
        have hda : Z5.mul da da = Z5.one := Z5.mul_left_cancel (a := a) (by rw [Z5.mul_one, ← Z5.mul_assoc]; exact (congrArg Prod.fst heq).symm)
        have hdr : Z3.mul dr dr = Z3.one := Z3.mul_left_cancel (a := r) (by rw [Z3.mul_one, ← Z3.mul_assoc]; exact (congrArg (fun p => p.2.2) heq).symm)
        exact Prod.ext hda hdr
      have hne3 : (Z5.mul a da, (false, Z3.mul r dr)) ≠ (Z5.mul (Z5.mul a da) da, (false, Z3.mul (Z3.mul r dr) dr)) := by
        intro heq; apply hh
        have hda : da = Z5.one := Z5.mul_left_cancel (a := Z5.mul a da) (by rw [Z5.mul_one]; exact (congrArg Prod.fst heq).symm)
        have hdr : dr = Z3.one := Z3.mul_left_cancel (a := Z3.mul r dr) (by rw [Z3.mul_one]; exact (congrArg (fun p => p.2.2) heq).symm)
        subst hda; subst hdr; rfl
      have heq_mul : G.mul (a, (false, r))
          (Z5.mul (Z5.mul a da) da, (false, Z3.mul (Z3.mul r dr) dr)) =
          G.mul (Z5.mul a da, (false, Z3.mul r dr)) (Z5.mul a da, (false, Z3.mul r dr)) := by
        apply Prod.ext
        · change Z5.mul a (Z5.mul (Z5.mul a da) da) = Z5.mul (Z5.mul a da) (Z5.mul a da)
          rw [← Z5.mul_assoc, zmGroup_comm 5 (by decide) a, Z5.mul_assoc]
        · apply Prod.ext; rfl
          change Z3.mul r (Z3.mul (Z3.mul r dr) dr) = Z3.mul (Z3.mul r dr) (Z3.mul r dr)
          rw [← Z3.mul_assoc, zmGroup_comm 3 (by decide) r, Z3.mul_assoc]
      exact hA _ _ _ hne1 hne2 hne3 heq_mul h1 h2 h3
    have bF := r3_Z5xZ3_le_4 _ hF
    dsimp only at bF
    have hfib : ∀ r : Fin 3, countFin (fun a : Fin 5 => A (a, (true, r))) ≤ 2 := by
      intro r
      have hfree5 : Zm3APFree (fun a : Fin 5 => A (a, (true, r))) := by
        intro x y z hxy hxz hyz hmod hAx hAy
        exact Classical.byContradiction fun hneF => by
          have hAz : A (z, (true, r)) = true := by cases h : A (z, (true, r)) with | true => rfl | false => exact absurd h hneF
          have hmul : G.mul (x, (true, r)) (z, (true, r)) = G.mul (y, (true, r)) (y, (true, r)) := by
            apply Prod.ext
            · apply Fin.ext; dsimp only [G, prodGroup, zmGroup]
              have h2y : y.val + y.val = 2 * y.val := by omega
              rw [h2y]; exact hmod
            · apply Prod.ext; rfl; apply Fin.ext; rfl
          exact hA (x, (true, r)) (y, (true, r)) (z, (true, r))
            (fun h => hxy (congrArg Prod.fst h)) (fun h => hxz (congrArg Prod.fst h)) (fun h => hyz (congrArg Prod.fst h))
            hmul hAx hAy hAz
      have h2le := r3_odd_cyclic_strict_half 5 (by decide) (by decide) _ hfree5; omega
    have hswap_T : ((List.finRange 5).map fun a => countFin (fun r : Fin 3 => A (a, (true, r)))).sum =
        ((List.finRange 3).map fun r => countFin (fun a : Fin 5 => A (a, (true, r)))).sum :=
      countFin_swap (fun (a : Fin 5) (r : Fin 3) => A (a, (true, r)))
    rw [hswap_T]
    have h0 := hfib ⟨0, by decide⟩; have h1 := hfib ⟨1, by decide⟩; have h2 := hfib ⟨2, by decide⟩
    have hsum_T : ((List.finRange 3).map fun r => countFin (fun a : Fin 5 => A (a, (true, r)))).sum =
        countFin (fun a : Fin 5 => A (a, (true, ⟨0, by decide⟩))) +
        countFin (fun a : Fin 5 => A (a, (true, ⟨1, by decide⟩))) +
        countFin (fun a : Fin 5 => A (a, (true, ⟨2, by decide⟩))) := by
      change countFin (fun a : Fin 5 => A (a, (true, ⟨0, by decide⟩))) +
        (countFin (fun a : Fin 5 => A (a, (true, ⟨1, by decide⟩))) +
        (countFin (fun a : Fin 5 => A (a, (true, ⟨2, by decide⟩))) + 0)) = _
      omega
    omega

/-- **GROUP 6 (`C_3 × D_{10}`, `|G| = 30` — EXACT `prog = 8, eq_dist = 12`, `+4` STRICT SEPARATION!):** -/
theorem exact_C3_x_D10 :
    let G := prodGroup (zmGroup 3 (by decide)) (dihedralGroup 5 (by decide))
    (∃ W : Fin 3 × (Bool × Fin 5) → Bool, countFinBoolFin W = 8 ∧ Prog3APFree G (fun x => W x = true)) ∧
    (∀ A : Fin 3 × (Bool × Fin 5) → Bool, Prog3APFree G (fun x => A x = true) → countFinBoolFin A ≤ 8) ∧
    (∃ W : Fin 3 × (Bool × Fin 5) → Bool, countFinBoolFin W = 12 ∧ Eq3APFreeDistinct G (fun x => W x = true)) ∧
    (∀ A : Fin 3 × (Bool × Fin 5) → Bool, Eq3APFreeDistinct G (fun x => A x = true) → countFinBoolFin A ≤ 12) := by
  intro G
  let wP : Fin 3 × (Bool × Fin 5) → Bool := fun p => (p.1.val == 0 || p.1.val == 1) && (p.2.2.val == 0 || p.2.2.val == 1)
  have hwP_free : Prog3APFree G (fun x => wP x = true) := by
    let L : List (Fin 3 × (Bool × Fin 5)) :=
      ((List.finRange 3).flatMap fun a =>
        ([false, true] : List Bool).flatMap fun s =>
          (List.finRange 5).map fun r => (a, (s, r))).filter wP
    have hmem : ∀ u, wP u = true → u ∈ L := by
      rintro ⟨a, s, r⟩ hw; refine List.mem_filter.mpr ⟨?_, hw⟩
      refine List.mem_flatMap.mpr ⟨a, List.mem_finRange a, List.mem_flatMap.mpr ⟨s, by cases s <;> simp,
        List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩⟩⟩
    have hok : L.all (fun g => L.all (fun x =>
        let h := G.mul (G.inv g) x
        if G.mul h h == G.one then true else !wP (G.mul x h))) = true := by decide +kernel
    intro g h hh h1 h2 h3
    have hsub1 := List.all_eq_true.mp (List.all_eq_true.mp hok g (hmem g h1)) (G.mul g h) (hmem _ h2)
    have hrec : G.mul (G.inv g) (G.mul g h) = h := by rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]
    simp only [hrec, beq_iff_eq, hh, ↓reduceIte, Bool.not_eq_true'] at hsub1
    rw [h3] at hsub1; exact Bool.noConfusion hsub1
  let wE : Fin 3 × (Bool × Fin 5) → Bool := fun p =>
    (p.1.val == 0 || p.1.val == 1) && (p.2.1 || p.2.2.val == 0)
  have hwE_free : Eq3APFreeDistinct G (fun x => wE x = true) := by
    let L : List (Nat × Bool × Nat) :=
      [(0, false, 0), (0, true, 0), (0, true, 1), (0, true, 2), (0, true, 3), (0, true, 4),
       (1, false, 0), (1, true, 0), (1, true, 1), (1, true, 2), (1, true, 3), (1, true, 4)]
    have hmem : ∀ u : Fin 3 × (Bool × Fin 5), wE u = true → (u.1.val, u.2.1, u.2.2.val) ∈ L := by
      rintro ⟨⟨a, ha⟩, s, ⟨r, hr⟩⟩ hw
      simp only [wE, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hw
      cases s with
      | false =>
        rcases hw.2 with h | rfl
        · exact Bool.noConfusion h
        · rcases hw.1 with rfl | rfl <;> simp [L]
      | true =>
        have hrc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
        rcases hw.1 with rfl | rfl <;> rcases hrc with rfl | rfl | rfl | rfl | rfl <;> simp [L]
    let mul35 : (Nat × Bool × Nat) → (Nat × Bool × Nat) → (Nat × Bool × Nat) := fun u v =>
      ((u.1 + v.1) % 3, boolXor u.2.1 v.2.1,
       match u.2.1 with | false => (u.2.2 + v.2.2) % 5 | true => (u.2.2 + 5 - v.2.2) % 5)
    have hok : L.all (fun x => L.all (fun y => L.all (fun z =>
        if x == y || x == z || y == z then true else mul35 x z != mul35 y y))) = true := by decide +kernel
    intro x y z hxy hxz hyz heq hx hy hz
    let tx := (x.1.val, x.2.1, x.2.2.val)
    let ty := (y.1.val, y.2.1, y.2.2.val)
    let tz := (z.1.val, z.2.1, z.2.2.val)
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hok tx (hmem x hx)) ty (hmem y hy)) tz (hmem z hz)
    have hne_t : ∀ (u v : Fin 3 × (Bool × Fin 5)), u ≠ v → (u.1.val, u.2.1, u.2.2.val) ≠ (v.1.val, v.2.1, v.2.2.val) := by
      intro u v huv he; apply huv
      exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Prod.ext (congrArg (fun p => p.2.1) he) (Fin.ext (congrArg (fun p => p.2.2) he)))
    have hf : (tx == ty || tx == tz || ty == tz) = false := by
      cases hb : (tx == ty || tx == tz || ty == tz)
      · rfl
      · simp only [Bool.or_eq_true, beq_iff_eq] at hb
        rcases hb with (h | h) | h
        · exact absurd h (hne_t x y hxy)
        · exact absurd h (hne_t x z hxz)
        · exact absurd h (hne_t y z hyz)
    simp only [hf, Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at h1
    apply h1
    have hm_proj : ∀ u v : Fin 3 × (Bool × Fin 5),
        mul35 (u.1.val, u.2.1, u.2.2.val) (v.1.val, v.2.1, v.2.2.val) =
        ((G.mul u v).1.val, (G.mul u v).2.1, (G.mul u v).2.2.val) := by
      rintro ⟨a, su, ru⟩ ⟨b, sv, rv⟩; cases su <;> rfl
    rw [hm_proj x z, hm_proj y y, heq]
  have hsplit : ∀ A : Fin 3 × (Bool × Fin 5) → Bool,
      countFinBoolFin A =
        ((List.finRange 3).map fun c => countFin (fun r : Fin 5 => A (c, (false, r)))).sum +
        ((List.finRange 3).map fun c => countFin (fun r : Fin 5 => A (c, (true, r)))).sum := by
    intro A; unfold countFinBoolFin countBoolFin
    have hadd : ∀ (L : List (Fin 3)) (f g : Fin 3 → Nat),
        (L.map fun a => f a + g a).sum = (L.map f).sum + (L.map g).sum := by
      intro L f g; induction L with | nil => simp | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; omega
    exact hadd (List.finRange 3) _ _
  have hZ3xZ5 : ∀ B : Fin 3 × Fin 5 → Bool,
      Prog3APFree (prodGroup (zmGroup 3 (by decide)) (zmGroup 5 (by decide))) (fun p => B p = true) →
      ((List.finRange 3).map fun c => countFin (fun r : Fin 5 => B (c, r))).sum ≤ 4 := by
    intro B hB
    have hswap : ((List.finRange 3).map fun c => countFin (fun r : Fin 5 => B (c, r))).sum =
        ((List.finRange 5).map fun r => countFin (fun c : Fin 3 => B (c, r))).sum :=
      countFin_swap (fun (c : Fin 3) (r : Fin 5) => B (c, r))
    rw [hswap]
    exact r3_Z5xZ3_le_4 (fun p => B (p.2, p.1)) (fun ⟨r, c⟩ ⟨dr, dc⟩ hh h1 h2 h3 =>
      hB (c, r) (dc, dr) (fun heq => hh (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))) h1 h2 h3)
  refine ⟨⟨wP, by decide +kernel, hwP_free⟩, fun A hA => ?_, ⟨wE, by decide +kernel, hwE_free⟩, fun A hA => ?_⟩
  · rw [hsplit A]
    have hF : Prog3APFree (prodGroup (zmGroup 3 (by decide)) (zmGroup 5 (by decide)))
        (fun p => A (p.1, (false, p.2)) = true) := by
      rintro ⟨c, r⟩ ⟨dc, dr⟩ hh h1 h2 h3
      exact hA (c, (false, r)) (dc, (false, dr))
        (fun heq => hh (Prod.ext (show (zmGroup 3 (by decide)).mul dc dc = (zmGroup 3 (by decide)).one from congrArg Prod.fst heq)
                                 (show (zmGroup 5 (by decide)).mul dr dr = (zmGroup 5 (by decide)).one from congrArg (fun p => p.2.2) heq))) h1 h2 h3
    have hT : Prog3APFree (prodGroup (zmGroup 3 (by decide)) (zmGroup 5 (by decide)))
        (fun p => A (p.1, (true, p.2)) = true) := by
      rintro ⟨c, r⟩ ⟨dc, dr⟩ hh h1 h2 h3
      let dr' := (zmGroup 5 (by decide)).inv dr
      have hhd : G.mul (dc, (false, dr')) (dc, (false, dr')) ≠ G.one := by
        intro heq; apply hh
        have h1' : (zmGroup 3 (by decide)).mul dc dc = (zmGroup 3 (by decide)).one := congrArg Prod.fst heq
        have h2' : (zmGroup 5 (by decide)).mul dr' dr' = (zmGroup 5 (by decide)).one := congrArg (fun p => p.2.2) heq
        have hdr : (zmGroup 5 (by decide)).mul dr dr = (zmGroup 5 (by decide)).one := by
          have : (zmGroup 5 (by decide)).mul ((zmGroup 5 (by decide)).mul dr dr)
              ((zmGroup 5 (by decide)).mul dr' dr') = (zmGroup 5 (by decide)).one := by
            rw [(zmGroup 5 (by decide)).mul_assoc, ← (zmGroup 5 (by decide)).mul_assoc dr dr' dr',
                (zmGroup 5 (by decide)).mul_right_inv, (zmGroup 5 (by decide)).one_mul,
                (zmGroup 5 (by decide)).mul_right_inv]
          rw [h2', (zmGroup 5 (by decide)).mul_one] at this; exact this
        exact Prod.ext h1' hdr
      have hs1 : G.mul (c, (true, r)) (dc, (false, dr')) = ((zmGroup 3 (by decide)).mul c dc, (true, (zmGroup 5 (by decide)).mul r dr)) := by
        apply Prod.ext; rfl; apply Prod.ext; rfl; apply Fin.ext
        dsimp only [G, prodGroup, dihedralGroup, zmGroup, dr']
        rcases dr with ⟨dv, hdv⟩; rcases r with ⟨rv, hrv⟩
        have : dv = 0 ∨ dv = 1 ∨ dv = 2 ∨ dv = 3 ∨ dv = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
      have hs2 : G.mul (G.mul (c, (true, r)) (dc, (false, dr'))) (dc, (false, dr')) =
          ((zmGroup 3 (by decide)).mul ((zmGroup 3 (by decide)).mul c dc) dc,
           (true, (zmGroup 5 (by decide)).mul ((zmGroup 5 (by decide)).mul r dr) dr)) := by
        rw [hs1]; apply Prod.ext; rfl; apply Prod.ext; rfl; apply Fin.ext
        dsimp only [G, prodGroup, dihedralGroup, zmGroup, dr']
        rcases dr with ⟨dv, hdv⟩; rcases r with ⟨rv, hrv⟩
        have : dv = 0 ∨ dv = 1 ∨ dv = 2 ∨ dv = 3 ∨ dv = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
      exact hA (c, (true, r)) (dc, (false, dr')) hhd h1 (by rw [hs1]; exact h2) (by rw [hs2]; exact h3)
    have bF := hZ3xZ5 _ hF; have bT := hZ3xZ5 _ hT
    dsimp only at bF bT; omega
  · rw [hsplit A]
    by_cases hexR : ∃ c : Fin 3, ∃ r : Fin 5, r.val ≠ 0 ∧ A (c, (false, r)) = true
    · rcases hexR with ⟨c, r, hr0, hAcr⟩
      have hF : Prog3APFree (prodGroup (zmGroup 3 (by decide)) (zmGroup 5 (by decide)))
          (fun p => A (p.1, (false, p.2)) = true) := by
        let Z3 := zmGroup 3 (by decide)
        let Z5 := zmGroup 5 (by decide)
        rintro ⟨a, b⟩ ⟨da, db⟩ hh h1 h2 h3
        have hne1 : (a, (false, b)) ≠ (Z3.mul a da, (false, Z5.mul b db)) := by
          intro heq; apply hh
          have hda : da = Z3.one := Z3.mul_left_cancel (a := a) (by rw [Z3.mul_one]; exact (congrArg Prod.fst heq).symm)
          have hdb : db = Z5.one := Z5.mul_left_cancel (a := b) (by rw [Z5.mul_one]; exact (congrArg (fun p => p.2.2) heq).symm)
          subst hda; subst hdb; rfl
        have hne2 : (a, (false, b)) ≠ (Z3.mul (Z3.mul a da) da, (false, Z5.mul (Z5.mul b db) db)) := by
          intro heq; apply hh
          have hda : Z3.mul da da = Z3.one := Z3.mul_left_cancel (a := a) (by rw [Z3.mul_one, ← Z3.mul_assoc]; exact (congrArg Prod.fst heq).symm)
          have hdb : Z5.mul db db = Z5.one := Z5.mul_left_cancel (a := b) (by rw [Z5.mul_one, ← Z5.mul_assoc]; exact (congrArg (fun p => p.2.2) heq).symm)
          exact Prod.ext hda hdb
        have hne3 : (Z3.mul a da, (false, Z5.mul b db)) ≠ (Z3.mul (Z3.mul a da) da, (false, Z5.mul (Z5.mul b db) db)) := by
          intro heq; apply hh
          have hda : da = Z3.one := Z3.mul_left_cancel (a := Z3.mul a da) (by rw [Z3.mul_one]; exact (congrArg Prod.fst heq).symm)
          have hdb : db = Z5.one := Z5.mul_left_cancel (a := Z5.mul b db) (by rw [Z5.mul_one]; exact (congrArg (fun p => p.2.2) heq).symm)
          subst hda; subst hdb; rfl
        have heq_mul : G.mul (a, (false, b))
            (Z3.mul (Z3.mul a da) da, (false, Z5.mul (Z5.mul b db) db)) =
            G.mul (Z3.mul a da, (false, Z5.mul b db)) (Z3.mul a da, (false, Z5.mul b db)) := by
          apply Prod.ext
          · change Z3.mul a (Z3.mul (Z3.mul a da) da) = Z3.mul (Z3.mul a da) (Z3.mul a da)
            rw [← Z3.mul_assoc, zmGroup_comm 3 (by decide) a, Z3.mul_assoc]
          · apply Prod.ext; rfl
            change Z5.mul b (Z5.mul (Z5.mul b db) db) = Z5.mul (Z5.mul b db) (Z5.mul b db)
            rw [← Z5.mul_assoc, zmGroup_comm 5 (by decide) b, Z5.mul_assoc]
        exact hA _ _ _ hne1 hne2 hne3 heq_mul h1 h2 h3
      have bF := hZ3xZ5 _ hF
      dsimp only at bF
      let Z5 := zmGroup 5 (by decide)
      let d : Fin 5 := Z5.mul r r
      have hd0 : d.val ≠ 0 := by dsimp only [d, Z5, zmGroup]; have := r.isLt; omega
      let fR : Fin 5 → Fin 5 := fun i => Z5.mul i (Z5.inv d)
      have hfR_inj : ∀ i1 i2, fR i1 = fR i2 → i1 = i2 := fun _ _ h => Z5.mul_right_cancel h
      have hmul_R : ∀ (a b : Fin 3) (i : Fin 5), (a.val + b.val) % 3 = (c.val + c.val) % 3 →
          G.mul (a, (true, i)) (b, (true, fR i)) = G.mul (c, (false, r)) (c, (false, r)) := by
        intro a b i hab
        apply Prod.ext
        · apply Fin.ext; exact hab
        · apply Prod.ext; rfl; apply Fin.ext
          dsimp only [G, prodGroup, dihedralGroup, fR, Z5, zmGroup, d]
          rcases i with ⟨iv, hiv⟩; rcases r with ⟨rv, hrv⟩; omega
      have hRc_le2 : countFin (fun i : Fin 5 => A (c, (true, i))) ≤ 2 := by
        have h2le := countFin_le_half_of_inj_disjoint (fun i : Fin 5 => A (c, (true, i))) fR hfR_inj (fun i hAi => by
          have hne_i : i ≠ fR i := by
            intro heq; have h1 : Z5.mul i Z5.one = Z5.mul i (Z5.inv d) := by rw [Z5.mul_one]; exact heq
            have h2 := Z5.mul_left_cancel h1
            have h3 : d = Z5.one := by rw [← Z5.inv_inv d, ← h2]; exact Fin.ext (by decide)
            exact hd0 (congrArg Fin.val h3)
          exact Classical.byContradiction fun hneF => by
            have hT : A (c, (true, fR i)) = true := by cases h' : A (c, (true, fR i)) with | true => rfl | false => exact absurd h' hneF
            exact hA (c, (true, i)) (c, (false, r)) (c, (true, fR i))
              (fun h => Bool.noConfusion (congrArg (fun p => p.2.1) h))
              (fun h => hne_i (congrArg (fun p => p.2.2) h))
              (fun h => Bool.noConfusion (congrArg (fun p => p.2.1) h))
              (hmul_R c c i rfl) hAi hAcr hT)
        omega
      let c1 : Fin 3 := ⟨(c.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
      let c2 : Fin 3 := ⟨(c.val + 2) % 3, Nat.mod_lt _ (by decide)⟩
      have hR12_le5 : countFin (fun i : Fin 5 => A (c1, (true, i))) + countFin (fun i : Fin 5 => A (c2, (true, i))) ≤ 5 := by
        apply countFin_pair_sum_le_of_inj_disjoint _ _ fR hfR_inj
        intro i hAi
        exact Classical.byContradiction fun hneF => by
          have hT : A (c2, (true, fR i)) = true := by cases h' : A (c2, (true, fR i)) with | true => rfl | false => exact absurd h' hneF
          have hc12 : c1 ≠ c2 := fun h => by have := congrArg Fin.val h; dsimp only [c1, c2] at this; have := c.isLt; omega
          have hsum3 : (c1.val + c2.val) % 3 = (c.val + c.val) % 3 := by dsimp only [c1, c2]; have := c.isLt; omega
          exact hA (c1, (true, i)) (c, (false, r)) (c2, (true, fR i))
            (fun h => Bool.noConfusion (congrArg (fun p => p.2.1) h))
            (fun h => hc12 (congrArg Prod.fst h))
            (fun h => Bool.noConfusion (congrArg (fun p => p.2.1) h))
            (hmul_R c1 c2 i hsum3) hAi hAcr hT
      have hsum3_eq : ((List.finRange 3).map fun a => countFin (fun i : Fin 5 => A (a, (true, i)))).sum =
          countFin (fun i : Fin 5 => A (c, (true, i))) +
          countFin (fun i : Fin 5 => A (c1, (true, i))) +
          countFin (fun i : Fin 5 => A (c2, (true, i))) := by
        have h3 : ((List.finRange 3).map fun a => countFin (fun i : Fin 5 => A (a, (true, i)))).sum =
            countFin (fun i : Fin 5 => A (⟨0, by decide⟩, (true, i))) +
            countFin (fun i : Fin 5 => A (⟨1, by decide⟩, (true, i))) +
            countFin (fun i : Fin 5 => A (⟨2, by decide⟩, (true, i))) := by
          change countFin (fun i : Fin 5 => A (⟨0, by decide⟩, (true, i))) +
            (countFin (fun i : Fin 5 => A (⟨1, by decide⟩, (true, i))) +
            (countFin (fun i : Fin 5 => A (⟨2, by decide⟩, (true, i))) + 0)) = _
          omega
        rw [h3]
        have hor : c = ⟨0, by decide⟩ ∨ c = ⟨1, by decide⟩ ∨ c = ⟨2, by decide⟩ := by
          rcases c with ⟨cv, hcv⟩
          have : cv = 0 ∨ cv = 1 ∨ cv = 2 := by omega
          rcases this with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        rcases hor with hce | hce | hce
        · have hc1 : c1 = ⟨1, by decide⟩ := Fin.ext (by dsimp only [c1]; rw [hce]; rfl)
          have hc2 : c2 = ⟨2, by decide⟩ := Fin.ext (by dsimp only [c2]; rw [hce]; rfl)
          rw [hce, hc1, hc2]
        · have hc1 : c1 = ⟨2, by decide⟩ := Fin.ext (by dsimp only [c1]; rw [hce]; rfl)
          have hc2 : c2 = ⟨0, by decide⟩ := Fin.ext (by dsimp only [c2]; rw [hce]; rfl)
          rw [hce, hc1, hc2]; omega
        · have hc1 : c1 = ⟨0, by decide⟩ := Fin.ext (by dsimp only [c1]; rw [hce]; rfl)
          have hc2 : c2 = ⟨1, by decide⟩ := Fin.ext (by dsimp only [c2]; rw [hce]; rfl)
          rw [hce, hc1, hc2]; omega
      rw [hsum3_eq]; omega
    · have hrot0 : ∀ (c : Fin 3) (r : Fin 5), r.val ≠ 0 → A (c, (false, r)) = false := fun c r hr0 =>
        Classical.byContradiction fun hne => hexR ⟨c, r, hr0, by cases h' : A (c, (false, r)) with | true => rfl | false => exact absurd h' hne⟩
      have hT_le2 : ((List.finRange 3).map fun c => countFin (fun r : Fin 5 => A (c, (false, r)))).sum ≤ 2 := by
        have hnot3 : ¬ (A (⟨0, by decide⟩, (false, ⟨0, by decide⟩)) = true ∧
                        A (⟨1, by decide⟩, (false, ⟨0, by decide⟩)) = true ∧
                        A (⟨2, by decide⟩, (false, ⟨0, by decide⟩)) = true) := by
          rintro ⟨h0, h1, h2⟩
          exact hA (⟨0, by decide⟩, (false, ⟨0, by decide⟩))
                   (⟨1, by decide⟩, (false, ⟨0, by decide⟩))
                   (⟨2, by decide⟩, (false, ⟨0, by decide⟩))
            (by decide) (by decide) (by decide) (by decide) h0 h1 h2
        have hcol : ∀ c : Fin 3, countFin (fun r : Fin 5 => A (c, (false, r))) =
            if A (c, (false, ⟨0, by decide⟩)) then 1 else 0 := by
          intro c; unfold countFin
          have h1 := hrot0 c ⟨1, by decide⟩ (by decide)
          have h2 := hrot0 c ⟨2, by decide⟩ (by decide)
          have h3 := hrot0 c ⟨3, by decide⟩ (by decide)
          have h4 := hrot0 c ⟨4, by decide⟩ (by decide)
          change ((⟨0, by decide⟩ :: ⟨1, by decide⟩ :: ⟨2, by decide⟩ :: ⟨3, by decide⟩ :: ⟨4, by decide⟩ :: ([] : List (Fin 5))).filter
            (fun r : Fin 5 => A (c, (false, r)))).length = _
          simp only [List.filter_cons, List.filter_nil, h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]
          cases A (c, (false, ⟨0, by decide⟩)) <;> rfl
        have hsum3 : ((List.finRange 3).map fun c => countFin (fun r : Fin 5 => A (c, (false, r)))).sum =
            countFin (fun r : Fin 5 => A (⟨0, by decide⟩, (false, r))) +
            countFin (fun r : Fin 5 => A (⟨1, by decide⟩, (false, r))) +
            countFin (fun r : Fin 5 => A (⟨2, by decide⟩, (false, r))) := by
          change countFin (fun r : Fin 5 => A (⟨0, by decide⟩, (false, r))) +
            (countFin (fun r : Fin 5 => A (⟨1, by decide⟩, (false, r))) +
            (countFin (fun r : Fin 5 => A (⟨2, by decide⟩, (false, r))) + 0)) = _
          omega
        rw [hsum3, hcol, hcol, hcol]
        cases h0 : A (⟨0, by decide⟩, (false, ⟨0, by decide⟩)) <;>
        cases h1 : A (⟨1, by decide⟩, (false, ⟨0, by decide⟩)) <;>
        cases h2 : A (⟨2, by decide⟩, (false, ⟨0, by decide⟩)) <;> simp_all
      have hfib : ∀ r : Fin 5, countFin (fun c : Fin 3 => A (c, (true, r))) ≤ 2 := by
        intro r
        have hnot3 : ¬ (A (⟨0, by decide⟩, (true, r)) = true ∧
                        A (⟨1, by decide⟩, (true, r)) = true ∧
                        A (⟨2, by decide⟩, (true, r)) = true) := by
          rintro ⟨h0, h1, h2⟩
          have hmul : G.mul (⟨0, by decide⟩, (true, r)) (⟨2, by decide⟩, (true, r)) =
                      G.mul (⟨1, by decide⟩, (true, r)) (⟨1, by decide⟩, (true, r)) := by
            apply Prod.ext
            · apply Fin.ext; rfl
            · apply Prod.ext; rfl; apply Fin.ext; rfl
          exact hA (⟨0, by decide⟩, (true, r)) (⟨1, by decide⟩, (true, r)) (⟨2, by decide⟩, (true, r))
            (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) hmul h0 h1 h2
        unfold countFin
        change ((⟨0, by decide⟩ :: ⟨1, by decide⟩ :: ⟨2, by decide⟩ :: ([] : List (Fin 3))).filter
          (fun c : Fin 3 => A (c, (true, r)))).length ≤ 2
        simp only [List.filter_cons, List.filter_nil]
        cases h0 : A (⟨0, by decide⟩, (true, r)) <;>
        cases h1 : A (⟨1, by decide⟩, (true, r)) <;>
        cases h2 : A (⟨2, by decide⟩, (true, r)) <;> simp_all
      have hswap_T : ((List.finRange 3).map fun c => countFin (fun r : Fin 5 => A (c, (true, r)))).sum =
          ((List.finRange 5).map fun r => countFin (fun c : Fin 3 => A (c, (true, r)))).sum :=
        countFin_swap (fun (c : Fin 3) (r : Fin 5) => A (c, (true, r)))
      rw [hswap_T]
      have f0 := hfib ⟨0, by decide⟩; have f1 := hfib ⟨1, by decide⟩; have f2 := hfib ⟨2, by decide⟩
      have f3 := hfib ⟨3, by decide⟩; have f4 := hfib ⟨4, by decide⟩
      have hsum5 : ((List.finRange 5).map fun r => countFin (fun c : Fin 3 => A (c, (true, r)))).sum =
          countFin (fun c : Fin 3 => A (c, (true, ⟨0, by decide⟩))) +
          countFin (fun c : Fin 3 => A (c, (true, ⟨1, by decide⟩))) +
          countFin (fun c : Fin 3 => A (c, (true, ⟨2, by decide⟩))) +
          countFin (fun c : Fin 3 => A (c, (true, ⟨3, by decide⟩))) +
          countFin (fun c : Fin 3 => A (c, (true, ⟨4, by decide⟩))) := by
        change countFin (fun c : Fin 3 => A (c, (true, ⟨0, by decide⟩))) +
          (countFin (fun c : Fin 3 => A (c, (true, ⟨1, by decide⟩))) +
          (countFin (fun c : Fin 3 => A (c, (true, ⟨2, by decide⟩))) +
          (countFin (fun c : Fin 3 => A (c, (true, ⟨3, by decide⟩))) +
          (countFin (fun c : Fin 3 => A (c, (true, ⟨4, by decide⟩))) + 0)))) = _
        omega
      omega

/-- Semidirect product `C_9 ⋊ C_3` (`a^9 = b^3 = 1, b a b⁻¹ = a^4`) on `Fin 9 × Fin 3`. -/
def c9P4 : Nat → Nat
  | 0 => 1
  | 1 => 4
  | _ => 7

def c9Inv4 : Nat → Nat
  | 0 => 1
  | 1 => 7
  | _ => 4

def c9Inv9 : Nat → Nat
  | 1 => 1
  | 2 => 5
  | 4 => 7
  | 5 => 2
  | 7 => 4
  | _ => 8

theorem c9Inv9_mul_inv_all :
    ([1, 2, 4, 5, 7, 8] : List Nat).all (fun a =>
      ([1, 2, 4, 5, 7, 8] : List Nat).all (fun b =>
        (List.range 9).all (fun x =>
          (c9Inv9 b * ((c9Inv9 a * x) % 9)) % 9 == (c9Inv9 ((a * b) % 9) * x) % 9))) = true := by
  decide +kernel

theorem c9Inv9_mul_inv {a b x : Nat}
    (ha : a ∈ ([1, 2, 4, 5, 7, 8] : List Nat))
    (hb : b ∈ ([1, 2, 4, 5, 7, 8] : List Nat)) (hx : x < 9) :
    (c9Inv9 b * ((c9Inv9 a * x) % 9)) % 9 = (c9Inv9 ((a * b) % 9) * x) % 9 := by
  have h1 := List.all_eq_true.mp c9Inv9_mul_inv_all a ha
  have h2 := List.all_eq_true.mp h1 b hb
  have h3 := List.all_eq_true.mp h2 x (List.mem_range.mpr hx)
  exact beq_iff_eq.mp h3

def c9SdpC3Group : FinGroup (Fin 9 × Fin 3) where
  mul x y :=
    (⟨(x.1.val + c9P4 x.2.val * y.1.val) % 9, Nat.mod_lt _ (by decide)⟩,
     ⟨(x.2.val + y.2.val) % 3, Nat.mod_lt _ (by decide)⟩)
  one := (⟨0, by decide⟩, ⟨0, by decide⟩)
  inv x :=
    let j' := (3 - x.2.val) % 3
    (⟨(9 - (c9P4 j' * x.1.val) % 9) % 9, Nat.mod_lt _ (by decide)⟩,
     ⟨j', Nat.mod_lt _ (by decide)⟩)
  mul_assoc a b c := by
    rcases a with ⟨⟨i1, hi1⟩, ⟨j1, hj1⟩⟩
    rcases b with ⟨⟨i2, hi2⟩, ⟨j2, hj2⟩⟩
    rcases c with ⟨⟨i3, hi3⟩, ⟨j3, hj3⟩⟩
    have h1 : j1 = 0 ∨ j1 = 1 ∨ j1 = 2 := by omega
    have h2 : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 := by omega
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
      (apply Prod.ext <;> apply Fin.ext <;> simp only [c9P4] <;> omega)
  mul_one a := by
    rcases a with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have h1 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases h1 with rfl | rfl | rfl <;> (apply Prod.ext <;> apply Fin.ext <;> simp only [c9P4] <;> omega)
  one_mul a := by
    rcases a with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    apply Prod.ext <;> apply Fin.ext <;> simp only [c9P4] <;> omega
  mul_left_inv a := by
    rcases a with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have h1 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases h1 with rfl | rfl | rfl <;> (apply Prod.ext <;> apply Fin.ext <;> simp only [c9P4] <;> omega)

def countC9Sdp (A : Fin 9 × Fin 3 → Bool) : Nat :=
  countFin (fun i => A (i, ⟨0, by decide⟩)) +
  countFin (fun i => A (i, ⟨1, by decide⟩)) +
  countFin (fun i => A (i, ⟨2, by decide⟩))

def isC9CosetProgFree (m : Nat) : Bool :=
  (List.range 9).all fun i =>
    if !m.testBit i then true
    else (List.range 8).all fun d' =>
      let d := d' + 1
      !(m.testBit ((i + d) % 9) && m.testBit ((i + 2 * d) % 9))

def isC9CosetEqFree (j m : Nat) : Bool :=
  let p4 := c9P4 j
  (List.range 9).all fun a =>
    if !m.testBit a then true
    else (List.range 9).all fun b =>
      if !m.testBit b || a == b then true
      else (List.range 9).all fun c =>
        if !m.testBit c || c == a || c == b then true
        else (a + p4 * c) % 9 != (b + p4 * b) % 9

def c9ProgForb2 (m0 m1 : Nat) : Nat :=
  (List.range 9).foldl (fun acc i0 =>
    if !m0.testBit i0 then acc
    else (List.range 9).foldl (fun acc2 i1 =>
      if !m1.testBit i1 then acc2
      else
        let k1 := (5 * i1 + 5 * i0) % 9
        let k2 := (8 * i0 + 2 * i1) % 9
        let k3 := (2 * i0 + 8 * i1) % 9
        acc2 ||| (1 <<< k1) ||| (1 <<< k2) ||| (1 <<< k3)) acc) 0

def c9EqForb2 (m0 m1 : Nat) : Nat :=
  (List.range 9).foldl (fun acc i0 =>
    if !m0.testBit i0 then acc
    else (List.range 9).foldl (fun acc2 i1 =>
      if !m1.testBit i1 then acc2
      else
        let k1 := (5 * i1 + 8 * i0) % 9
        let k2 := (5 * i1 + 2 * i0) % 9
        let k3 := (5 * i0 + 2 * i1) % 9
        let k4 := (2 * i0 + 2 * i1) % 9
        let k5 := (8 * i0 + 8 * i1) % 9
        let k6 := (8 * i1 + 5 * i0) % 9
        acc2 ||| (1 <<< k1) ||| (1 <<< k2) ||| (1 <<< k3) ||| (1 <<< k4) ||| (1 <<< k5) ||| (1 <<< k6)) acc) 0

def verifyC9SdpProgLe8 : Bool :=
  let c9All := (List.range 512).filter isC9CosetProgFree
  let orbOk := c9All.all fun m =>
    let sz := popN 9 m
    if sz ≤ 2 then true
    else if sz == 3 then
      ([1, 2, 4, 5, 7, 8] : List Nat).any fun u => (List.range 9).any fun t =>
        ((List.range 9).foldl (fun acc i => if m.testBit i then acc ||| (1 <<< ((u * i + t) % 9)) else acc) 0) == 11
    else if sz == 4 then
      ([1, 2, 4, 5, 7, 8] : List Nat).any fun u => (List.range 9).any fun t =>
        ((List.range 9).foldl (fun acc i => if m.testBit i then acc ||| (1 <<< ((u * i + t) % 9)) else acc) 0) == 27
    else false
  let c9_3  := c9All.filter fun m => popN 9 m == 3
  let c9_14 := c9All.filter fun m => 1 ≤ popN 9 m
  let checkPair := fun (sz0 m0 : Nat) (m1s : List Nat) =>
    m1s.all fun m1 =>
      let s1 := popN 9 m1
      let need2 := 9 - sz0 - s1
      let forb2 := c9ProgForb2 m0 m1
      let av2 := 511 &&& (511 ^^^ forb2)
      if popN 9 av2 < need2 then true
      else c9All.all fun m2 =>
        if popN 9 m2 < need2 || sz0 < popN 9 m2 then true
        else (m2 &&& forb2) != 0
  orbOk && checkPair 3 11 c9_3 && checkPair 4 27 c9_14

def c9CosetEqList (j : Nat) : List Nat :=
  (List.range 512).filter (isC9CosetEqFree j)

def c9IsCan0 (m : Nat) : Bool :=
  1 ≤ popN 9 m &&
  ([1, 2, 4, 5, 7, 8] : List Nat).all fun u =>
    m ≤ (List.range 9).foldl (fun acc i => if m.testBit i then acc ||| (1 <<< ((u * i) % 9)) else acc) 0

def c9CanCoset0Eq : List Nat :=
  (c9CosetEqList 0).filter c9IsCan0

theorem mem_c9CosetEqList {j m : Nat} (hlt : m < 512) (hf : isC9CosetEqFree j m = true) :
    m ∈ c9CosetEqList j := by
  unfold c9CosetEqList; exact List.mem_filter.mpr ⟨List.mem_range.mpr hlt, hf⟩

theorem mem_c9CanCoset0Eq {m : Nat} (hm0 : m ∈ c9CosetEqList 0) (hc : c9IsCan0 m = true) :
    m ∈ c9CanCoset0Eq := by
  unfold c9CanCoset0Eq; exact List.mem_filter.mpr ⟨hm0, hc⟩

def verifyC9SdpEqLe8 : Bool :=
  let c0 := c9CosetEqList 0
  let c1 := c9CosetEqList 1
  let c2 := c9CosetEqList 2
  let cap4 := c0.all (fun m => popN 9 m ≤ 4) && c1.all (fun m => popN 9 m ≤ 4) && c2.all (fun m => popN 9 m ≤ 4)
  let pairsOk := c9CanCoset0Eq.all fun m0 =>
    let s0 := popN 9 m0
    c1.all fun m1 =>
      let s1 := popN 9 m1
      if s0 + s1 + 4 < 9 then true
      else
        let need2 := 9 - s0 - s1
        let forb2 := c9EqForb2 m0 m1
        let av2 := 511 &&& (511 ^^^ forb2)
        if popN 9 av2 < need2 then true
        else c2.all fun m2 =>
          if popN 9 m2 < need2 then true
          else (m2 &&& forb2) != 0
  cap4 && pairsOk

theorem c9SdpC3_certs_pure_kernel :
    verifyC9SdpProgLe8 = true ∧ verifyC9SdpEqLe8 = true := by
  decide +kernel

theorem c9SdpEqCert_unpack :
    (∀ m ∈ c9CosetEqList 1, popN 9 m ≤ 4) ∧
    (∀ m ∈ c9CosetEqList 2, popN 9 m ≤ 4) ∧
    (∀ m0 ∈ c9CanCoset0Eq, ∀ m1 ∈ c9CosetEqList 1,
      ¬ (popN 9 m0 + popN 9 m1 + 4 < 9) →
      ¬ (popN 9 (511 &&& (511 ^^^ c9EqForb2 m0 m1)) < 9 - popN 9 m0 - popN 9 m1) →
      ∀ m2 ∈ c9CosetEqList 2,
        ¬ (popN 9 m2 < 9 - popN 9 m0 - popN 9 m1) →
        (m2 &&& c9EqForb2 m0 m1) ≠ 0) := by
  have hcert := c9SdpC3_certs_pure_kernel.2
  unfold verifyC9SdpEqLe8 at hcert
  dsimp only at hcert
  simp only [Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨⟨_, hcap1⟩, hcap2⟩, hpairs⟩
  refine ⟨fun m hm => of_decide_eq_true (List.all_eq_true.mp hcap1 m hm),
          fun m hm => of_decide_eq_true (List.all_eq_true.mp hcap2 m hm),
          fun m0 hm0 m1 hm1 hlt9 hav m2 hm2 hs2 => ?_⟩
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hpairs m0 hm0) m1 hm1
  simp only [hlt9, hav, ↓reduceIte] at h1
  have h2 := List.all_eq_true.mp h1 m2 hm2
  simp only [hs2, ↓reduceIte, bne_iff_ne] at h2
  exact h2

private theorem c9SdpC3_prog_le_8 :
    ∀ A : Fin 9 × Fin 3 → Bool, Prog3APFree c9SdpC3Group (fun x => A x = true) → countC9Sdp A ≤ 8 := by
    let G := c9SdpC3Group
    intro A hA
    have hrot_pres : ∀ (j0 : Fin 3),
        let B : Fin 9 × Fin 3 → Bool := fun p => A (G.mul (⟨0, by decide⟩, j0) p)
        countC9Sdp B = countC9Sdp A ∧ Prog3APFree G (fun x => B x = true) := by
      intro j0; dsimp only; constructor
      · have hperm : ∀ j : Fin 3,
            countFin (fun i : Fin 9 => A (G.mul (⟨0, by decide⟩, j0) (i, j))) =
            countFin (fun i : Fin 9 => A (i, ⟨(j0.val + j.val) % 3, Nat.mod_lt _ (by decide)⟩)) := by
          intro j
          let f : Fin 9 → Fin 9 := fun i => ⟨(c9P4 j0.val * i.val) % 9, Nat.mod_lt _ (by decide)⟩
          have hf_inj : ∀ a b, f a = f b → a = b := by
            intro a b heq; have hv := congrArg Fin.val heq; dsimp only [f] at hv
            rcases j0 with ⟨jv, hjv⟩; have hor : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
            apply Fin.ext; have ha := a.isLt; have hb := b.isLt
            rcases hor with rfl | rfl | rfl <;> (simp only [c9P4] at hv; omega)
          have hf_surj : ∀ y : Fin 9, ∃ x : Fin 9, f x = y := by
            intro y
            refine ⟨⟨(c9Inv4 j0.val * y.val) % 9, Nat.mod_lt _ (by decide)⟩, ?_⟩
            apply Fin.ext; dsimp only [f]
            rcases j0 with ⟨jv, hjv⟩; have hor : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
            have hy := y.isLt; rcases hor with rfl | rfl | rfl <;> (simp only [c9P4, c9Inv4]; omega)
          apply countFin_bijection _ _ f hf_inj hf_surj
          intro x; congr 1; apply Prod.ext
          · apply Fin.ext; dsimp only [G, c9SdpC3Group, f]; simp
          · rfl
        unfold countC9Sdp; rw [hperm ⟨0, by decide⟩, hperm ⟨1, by decide⟩, hperm ⟨2, by decide⟩]
        have hor : j0 = ⟨0, by decide⟩ ∨ j0 = ⟨1, by decide⟩ ∨ j0 = ⟨2, by decide⟩ := by
          rcases j0 with ⟨jv, hjv⟩
          have : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
          rcases this with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        rcases hor with rfl | rfl | rfl
        · rfl
        · change countFin (fun i => A (i, ⟨1, by decide⟩)) + countFin (fun i => A (i, ⟨2, by decide⟩)) + countFin (fun i => A (i, ⟨0, by decide⟩)) = _; omega
        · change countFin (fun i => A (i, ⟨2, by decide⟩)) + countFin (fun i => A (i, ⟨0, by decide⟩)) + countFin (fun i => A (i, ⟨1, by decide⟩)) = _; omega
      · intro g h hh h1 h2 h3
        have hs1 : G.mul (⟨0, by decide⟩, j0) (G.mul g h) = G.mul (G.mul (⟨0, by decide⟩, j0) g) h := (G.mul_assoc ..).symm
        have hs2 : G.mul (⟨0, by decide⟩, j0) (G.mul (G.mul g h) h) = G.mul (G.mul (G.mul (⟨0, by decide⟩, j0) g) h) h := by
          rw [← G.mul_assoc, ← G.mul_assoc]
        rw [hs1] at h2; rw [hs2] at h3; exact hA _ h hh h1 h2 h3
    have hmax_case : ∀ B : Fin 9 × Fin 3 → Bool,
        Prog3APFree G (fun x => B x = true) →
        countFin (fun i => B (i, ⟨1, by decide⟩)) ≤ countFin (fun i => B (i, ⟨0, by decide⟩)) →
        countFin (fun i => B (i, ⟨2, by decide⟩)) ≤ countFin (fun i => B (i, ⟨0, by decide⟩)) →
        countC9Sdp B ≤ 8 := by
      intro B hB h10 h20
      have haff_pres : ∀ (u t : Nat), u ∈ ([1, 2, 4, 5, 7, 8] : List Nat) →
          let C : Fin 9 × Fin 3 → Bool := fun p =>
            B (⟨(c9Inv9 u * (p.1.val + 9 - t % 9)) % 9, Nat.mod_lt _ (by decide)⟩, p.2)
          countC9Sdp C = countC9Sdp B ∧ Prog3APFree G (fun x => C x = true) ∧
          (∀ j : Fin 3, countFin (fun i => C (i, j)) = countFin (fun i => B (i, j))) ∧
          maskOfFin (fun i : Fin 9 => C (i, ⟨0, by decide⟩)) =
            (List.range 9).foldl (fun acc i =>
              if (maskOfFin (fun x : Fin 9 => B (x, ⟨0, by decide⟩))).testBit i then acc ||| (1 <<< ((u * i + t) % 9)) else acc) 0 := by
        intro u t hu
        let ψ : Fin 9 × Fin 3 → Fin 9 × Fin 3 := fun p => (⟨(c9Inv9 u * (p.1.val + 9 - t % 9)) % 9, Nat.mod_lt _ (by decide)⟩, p.2)
        have hψ_coset : ∀ j : Fin 3, countFin (fun i : Fin 9 => B (ψ (i, j))) = countFin (fun i : Fin 9 => B (i, j)) := by
          intro j
          exact countFin_bijection (fun i : Fin 9 => B (ψ (i, j))) (fun i : Fin 9 => B (i, j)) (fun i => (ψ (i, j)).1)
            (fun a b heq => by
              have hv := congrArg Fin.val heq; dsimp only [ψ] at hv
              have ha := a.isLt; have hb := b.isLt; apply Fin.ext
              rcases (by simpa using hu : u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 5 ∨ u = 7 ∨ u = 8) with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [c9Inv9] at hv; omega))
            (fun y => ⟨⟨(u * y.val + t) % 9, Nat.mod_lt _ (by decide)⟩, Fin.ext (by
              dsimp only [ψ]; have hy := y.isLt
              rcases (by simpa using hu : u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 5 ∨ u = 7 ∨ u = 8) with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [c9Inv9]; omega))⟩)
            (fun _ => rfl)
        have hψ_3ap : Prog3APFree G (fun x => B (ψ x) = true) := by
          intro g h hh h1 h2 h3
          let h' : Fin 9 × Fin 3 := (⟨(c9Inv9 u * h.1.val) % 9, Nat.mod_lt _ (by decide)⟩, h.2)
          have hh' : G.mul h' h' ≠ G.one := by
            intro heq; apply hh
            have hfst := congrArg (fun p => p.1.val) heq; have hsnd := congrArg (fun p => p.2.val) heq
            dsimp only [G, c9SdpC3Group, h'] at hfst hsnd
            apply Prod.ext <;> apply Fin.ext <;> dsimp only [G, c9SdpC3Group]
            · rcases h with ⟨⟨hv, hlt⟩, ⟨jv, hjlt⟩⟩; have hj : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
              rcases (by simpa using hu : u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 5 ∨ u = 7 ∨ u = 8) with rfl | rfl | rfl | rfl | rfl | rfl <;>
                rcases hj with rfl | rfl | rfl <;> (simp only [c9P4, c9Inv9] at hfst ⊢; omega)
            · exact hsnd
          have hstep : ∀ x : Fin 9 × Fin 3, ψ (G.mul x h) = G.mul (ψ x) h' := by
            rintro ⟨⟨xi, hxi⟩, ⟨xj, hxj⟩⟩; rcases h with ⟨⟨hi, hhi⟩, ⟨hj, hhj⟩⟩
            apply Prod.ext <;> try rfl
            apply Fin.ext; dsimp only [ψ, G, c9SdpC3Group, h']
            have hjc : xj = 0 ∨ xj = 1 ∨ xj = 2 := by omega
            rcases (by simpa using hu : u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 5 ∨ u = 7 ∨ u = 8) with rfl | rfl | rfl | rfl | rfl | rfl <;>
              rcases hjc with rfl | rfl | rfl <;> (simp only [c9P4, c9Inv9]; omega)
          rw [hstep g] at h2; rw [hstep (G.mul g h), hstep g] at h3
          exact hB (ψ g) h' hh' h1 h2 h3
        refine ⟨by unfold countC9Sdp; rw [hψ_coset, hψ_coset, hψ_coset], hψ_3ap, hψ_coset, ?_⟩
        apply Nat.eq_of_testBit_eq; intro k
        have hfold_lt : ∀ (L : List Nat) (acc : Nat), acc < 2 ^ 9 →
            (L.foldl (fun a i => if (maskOfFin (fun x : Fin 9 => B (x, ⟨0, by decide⟩))).testBit i then a ||| (1 <<< ((u * i + t) % 9)) else a) acc) < 2 ^ 9 := by
          intro L; induction L with | nil => intro acc h; exact h | cons x xs ih =>
            intro acc hacc; simp only [List.foldl_cons]; apply ih; split
            · exact Nat.or_lt_two_pow hacc (by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide)))
            · exact hacc
        by_cases hk : k < 9
        · rw [maskOfFin_testBit _ ⟨k, hk⟩]
          have hbit_rhs : ∀ (L : List Nat) (acc : Nat),
              (L.foldl (fun a i => if (maskOfFin (fun x : Fin 9 => B (x, ⟨0, by decide⟩))).testBit i then a ||| (1 <<< ((u * i + t) % 9)) else a) acc).testBit k = true ↔
              acc.testBit k = true ∨ ∃ i ∈ L, (maskOfFin (fun x : Fin 9 => B (x, ⟨0, by decide⟩))).testBit i = true ∧ (u * i + t) % 9 = k := by
            intro L; induction L with | nil => intro acc; simp | cons x xs ih =>
              intro acc; simp only [List.foldl_cons, ih]; constructor
              · rintro (hacc | ⟨i, hi, hbi, hmod⟩)
                · cases hbx : (maskOfFin (fun z : Fin 9 => B (z, ⟨0, by decide⟩))).testBit x with
                  | false => simp only [hbx, Bool.false_eq_true, ↓reduceIte] at hacc; left; exact hacc
                  | true =>
                    simp only [hbx, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true] at hacc
                    rcases hacc with h1 | h2
                    · left; exact h1
                    · right; refine ⟨x, List.mem_cons_self .., hbx, ?_⟩
                      simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h2
                      cases hd : k - (u * x + t) % 9 with
                      | zero => omega
                      | succ r =>
                        have h2r := h2.2
                        rw [hd, Nat.testBit_succ] at h2r
                        change (0 : Nat).testBit r = true at h2r
                        rw [Nat.zero_testBit] at h2r; exact Bool.noConfusion h2r
                · right; exact ⟨i, List.mem_cons_of_mem x hi, hbi, hmod⟩
              · rintro (hacc | ⟨i, hi, hbi, hmod⟩)
                · left; cases hbx : (maskOfFin (fun z : Fin 9 => B (z, ⟨0, by decide⟩))).testBit x with
                  | false => simp [hacc] | true => simp [Nat.testBit_or, hacc]
                · rcases List.mem_cons.mp hi with rfl | hmem
                  · left; simp only [hbi, ↓reduceIte, Nat.testBit_or, hmod, Nat.testBit_shiftLeft]; simp
                  · right; exact ⟨i, hmem, hbi, hmod⟩
          have hiff : B (ψ (⟨k, hk⟩, ⟨0, by decide⟩)) = true ↔
              ((List.range 9).foldl (fun a i => if (maskOfFin (fun x : Fin 9 => B (x, ⟨0, by decide⟩))).testBit i then a ||| (1 <<< ((u * i + t) % 9)) else a) 0).testBit k = true := by
            rw [hbit_rhs]; simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]; constructor
            · intro hBψ; let i0 := (c9Inv9 u * (k + 9 - t % 9)) % 9; have hi0 : i0 < 9 := Nat.mod_lt _ (by decide)
              refine ⟨i0, List.mem_range.mpr hi0, by rw [maskOfFin_testBit _ ⟨i0, hi0⟩]; exact hBψ, ?_⟩
              dsimp only [i0]
              rcases (by simpa using hu : u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 5 ∨ u = 7 ∨ u = 8) with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [c9Inv9]; omega)
            · rintro ⟨i, hi, hbi, hmod⟩; have hilt : i < 9 := List.mem_range.mp hi
              rw [maskOfFin_testBit _ ⟨i, hilt⟩] at hbi
              have heq_i : (⟨(c9Inv9 u * (k + 9 - t % 9)) % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) = ⟨i, hilt⟩ := by
                apply Fin.ext
                rcases (by simpa using hu : u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 5 ∨ u = 7 ∨ u = 8) with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [c9Inv9]; omega)
              dsimp only [ψ]; rw [heq_i]; exact hbi
          cases hL : B (ψ (⟨k, hk⟩, ⟨0, by decide⟩)) <;>
          cases hR : ((List.range 9).foldl (fun a i => if (maskOfFin (fun x : Fin 9 => B (x, ⟨0, by decide⟩))).testBit i then a ||| (1 <<< ((u * i + t) % 9)) else a) 0).testBit k
          · exact hL
          · exact absurd (hiff.mpr hR) (by rw [hL]; decide)
          · exact absurd (hiff.mp hL) (by rw [hR]; decide)
          · exact hL
        · have hpow : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (maskOfFin_lt _) hpow),
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hfold_lt _ 0 (by decide)) hpow)]
      have hcoset_prog : ∀ (C : Fin 9 × Fin 3 → Bool), Prog3APFree G (fun x => C x = true) →
          ∀ j : Fin 3, isC9CosetProgFree (maskOfFin (fun i : Fin 9 => C (i, j))) = true := by
        intro C hC j; unfold isC9CosetProgFree; rw [List.all_eq_true]; intro i hi
        have hilt : i < 9 := List.mem_range.mp hi
        cases hbi : (maskOfFin (fun x : Fin 9 => C (x, j))).testBit i with
        | false => simp
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true]
          intro d' hd'; have hdlt : d' < 8 := List.mem_range.mp hd'; let d := d' + 1
          simp only [Bool.not_eq_true', Bool.and_eq_false_iff]; rw [maskOfFin_testBit _ ⟨i, hilt⟩] at hbi
          let h : Fin 9 × Fin 3 := (⟨(c9Inv4 j.val * d) % 9, Nat.mod_lt _ (by decide)⟩, ⟨0, by decide⟩)
          have hh : G.mul h h ≠ G.one := by
            intro heq; have hv := congrArg (fun p => p.1.val) heq; dsimp only [G, c9SdpC3Group, h, d] at hv
            rcases j with ⟨jv, hjv⟩; have hor : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
            rcases hor with rfl | rfl | rfl <;> (simp only [c9P4, c9Inv4] at hv; omega)
          have hs1 : G.mul (⟨i, hilt⟩, j) h = (⟨(i + d) % 9, Nat.mod_lt _ (by decide)⟩, j) := by
            apply Prod.ext
            · apply Fin.ext; dsimp only [G, c9SdpC3Group, h]
              rcases j with ⟨jv, hjv⟩; have hor : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
              rcases hor with rfl | rfl | rfl <;> (simp only [c9P4, c9Inv4]; omega)
            · apply Fin.ext; dsimp only [G, c9SdpC3Group, h]; simp [Nat.mod_eq_of_lt j.isLt]
          have hs2 : G.mul (G.mul (⟨i, hilt⟩, j) h) h = (⟨(i + 2 * d) % 9, Nat.mod_lt _ (by decide)⟩, j) := by
            rw [hs1]; apply Prod.ext
            · apply Fin.ext; dsimp only [G, c9SdpC3Group, h]
              rcases j with ⟨jv, hjv⟩; have hor : jv = 0 ∨ jv = 1 ∨ jv = 2 := by omega
              rcases hor with rfl | rfl | rfl <;> (simp only [c9P4, c9Inv4]; omega)
            · apply Fin.ext; dsimp only [G, c9SdpC3Group, h]; simp [Nat.mod_eq_of_lt j.isLt]
          cases h1 : C (⟨(i + d) % 9, Nat.mod_lt _ (by decide)⟩, j) with
          | false => left; rw [maskOfFin_testBit _ ⟨(i + d) % 9, Nat.mod_lt _ (by decide)⟩]; exact h1
          | true =>
            cases h2 : C (⟨(i + 2 * d) % 9, Nat.mod_lt _ (by decide)⟩, j) with
            | false => right; rw [maskOfFin_testBit _ ⟨(i + 2 * d) % 9, Nat.mod_lt _ (by decide)⟩]; exact h2
            | true => exfalso; exact hC (⟨i, hilt⟩, j) h hh hbi (by rw [hs1]; exact h1) (by rw [hs2]; exact h2)
      have hcross_prog : ∀ (C : Fin 9 × Fin 3 → Bool), Prog3APFree G (fun x => C x = true) →
          (maskOfFin (fun i => C (i, ⟨2, by decide⟩)) &&&
            c9ProgForb2 (maskOfFin (fun i => C (i, ⟨0, by decide⟩))) (maskOfFin (fun i => C (i, ⟨1, by decide⟩)))) = 0 := by
        intro C hC
        let m0 := maskOfFin (fun i : Fin 9 => C (i, ⟨0, by decide⟩))
        let m1 := maskOfFin (fun i : Fin 9 => C (i, ⟨1, by decide⟩))
        let m2 := maskOfFin (fun i : Fin 9 => C (i, ⟨2, by decide⟩))
        apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and, Nat.zero_testBit]
        by_cases hk : k < 9
        · cases hm2k : m2.testBit k with
          | false => simp
          | true =>
            simp only [Bool.true_and]; rw [maskOfFin_testBit _ ⟨k, hk⟩] at hm2k
            cases hf2k : (c9ProgForb2 m0 m1).testBit k with
            | false => rfl
            | true =>
              exfalso
              have hpack : ∃ i0 < 9, ∃ i1 < 9, m0.testBit i0 = true ∧ m1.testBit i1 = true ∧
                  (k = (5 * i1 + 5 * i0) % 9 ∨ k = (8 * i0 + 2 * i1) % 9 ∨ k = (2 * i0 + 8 * i1) % 9) := by
                have h2 : ∀ (L0 : List Nat) (acc : Nat),
                    (L0.foldl (fun acc i0 =>
                      if !m0.testBit i0 then acc
                      else (List.range 9).foldl (fun acc2 i1 =>
                        if !m1.testBit i1 then acc2
                        else acc2 ||| (1 <<< ((5 * i1 + 5 * i0) % 9)) ||| (1 <<< ((8 * i0 + 2 * i1) % 9)) ||| (1 <<< ((2 * i0 + 8 * i1) % 9))) acc) acc).testBit k = true →
                    acc.testBit k = true ∨ ∃ i0 ∈ L0, ∃ i1 ∈ List.range 9, m0.testBit i0 = true ∧ m1.testBit i1 = true ∧
                      (k = (5 * i1 + 5 * i0) % 9 ∨ k = (8 * i0 + 2 * i1) % 9 ∨ k = (2 * i0 + 8 * i1) % 9) := by
                  intro L0; induction L0 with | nil => intro acc h; left; exact h | cons i0 ts ih0 =>
                    intro acc h; simp only [List.foldl_cons] at h
                    rcases ih0 _ h with hacc | ⟨a, ha, b, hb, hma, hmb, hor⟩
                    · cases hm0i : m0.testBit i0 with
                      | false => simp only [hm0i, Bool.not_false, ↓reduceIte] at hacc; left; exact hacc
                      | true =>
                        simp only [hm0i, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hacc
                        have hin : ∀ (L1 : List Nat) (acc2 : Nat),
                            (L1.foldl (fun a i1 =>
                              if !m1.testBit i1 then a
                              else a ||| (1 <<< ((5 * i1 + 5 * i0) % 9)) ||| (1 <<< ((8 * i0 + 2 * i1) % 9)) ||| (1 <<< ((2 * i0 + 8 * i1) % 9))) acc2).testBit k = true →
                            acc2.testBit k = true ∨ ∃ i1 ∈ L1, m1.testBit i1 = true ∧
                              (k = (5 * i1 + 5 * i0) % 9 ∨ k = (8 * i0 + 2 * i1) % 9 ∨ k = (2 * i0 + 8 * i1) % 9) := by
                          intro L1; induction L1 with | nil => intro a h'; left; exact h' | cons i1 rs ih1 =>
                            intro a h'; simp only [List.foldl_cons] at h'
                            rcases ih1 _ h' with ha' | ⟨b, hb, hmb, hor⟩
                            · cases hm1i : m1.testBit i1 with
                              | false => simp only [hm1i, Bool.not_false, ↓reduceIte] at ha'; left; exact ha'
                              | true =>
                                simp only [hm1i, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true] at ha'
                                have h1l : ∀ a' : Nat, ((1 <<< a') : Nat).testBit k = true → k = a' := by
                                  intro a' ht; simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at ht
                                  cases hd : k - a' with | zero => omega | succ r => rw [hd] at ht; simp [Nat.testBit_succ] at ht
                                rcases ha' with ((ha1 | hbit1) | hbit2) | hbit3
                                · left; exact ha1
                                · right; exact ⟨i1, List.mem_cons_self .., hm1i, Or.inl (h1l _ hbit1)⟩
                                · right; exact ⟨i1, List.mem_cons_self .., hm1i, Or.inr (Or.inl (h1l _ hbit2))⟩
                                · right; exact ⟨i1, List.mem_cons_self .., hm1i, Or.inr (Or.inr (h1l _ hbit3))⟩
                            · right; exact ⟨b, List.mem_cons_of_mem i1 hb, hmb, hor⟩
                        rcases hin (List.range 9) acc hacc with hacc' | ⟨i1, hi1, hm1i, hor⟩
                        · left; exact hacc'
                        · right; exact ⟨i0, List.mem_cons_self .., i1, hi1, hm0i, hm1i, hor⟩
                    · right; exact ⟨a, List.mem_cons_of_mem i0 ha, b, hb, hma, hmb, hor⟩
                rcases h2 (List.range 9) 0 hf2k with h0 | ⟨i0, hi0, i1, hi1, hm0i, hm1i, hor⟩
                · simp at h0
                · exact ⟨i0, List.mem_range.mp hi0, i1, List.mem_range.mp hi1, hm0i, hm1i, hor⟩
              rcases hpack with ⟨i0, hi0, i1, hi1, hm0i, hm1i, hor⟩
              rw [maskOfFin_testBit _ ⟨i0, hi0⟩] at hm0i; rw [maskOfFin_testBit _ ⟨i1, hi1⟩] at hm1i
              rcases hor with hk1 | hk2 | hk3
              · let h : Fin 9 × Fin 3 := (⟨(i1 + 9 - i0) % 9, Nat.mod_lt _ (by decide)⟩, ⟨1, by decide⟩)
                have hh : G.mul h h ≠ G.one := by intro heq; have := congrArg (fun p => p.2.val) heq; dsimp only [G, c9SdpC3Group, h] at this; omega
                have hs1 : G.mul (⟨i0, hi0⟩, ⟨0, by decide⟩) h = (⟨i1, hi1⟩, ⟨1, by decide⟩) := by apply Prod.ext <;> apply Fin.ext <;> simp only [G, c9SdpC3Group, c9P4, h] <;> omega
                have hs2 : G.mul (G.mul (⟨i0, hi0⟩, ⟨0, by decide⟩) h) h = (⟨k, hk⟩, ⟨2, by decide⟩) := by rw [hs1]; apply Prod.ext <;> apply Fin.ext <;> simp only [G, c9SdpC3Group, c9P4, h] <;> omega
                exact hC _ h hh hm0i (by rw [hs1]; exact hm1i) (by rw [hs2]; exact hm2k)
              · let h : Fin 9 × Fin 3 := (⟨(7 * (i0 + 9 - i1)) % 9, Nat.mod_lt _ (by decide)⟩, ⟨2, by decide⟩)
                have hh : G.mul h h ≠ G.one := by intro heq; have := congrArg (fun p => p.2.val) heq; dsimp only [G, c9SdpC3Group, h] at this; omega
                have hs1 : G.mul (⟨i1, hi1⟩, ⟨1, by decide⟩) h = (⟨i0, hi0⟩, ⟨0, by decide⟩) := by apply Prod.ext <;> apply Fin.ext <;> simp only [G, c9SdpC3Group, c9P4, h] <;> omega
                have hs2 : G.mul (G.mul (⟨i1, hi1⟩, ⟨1, by decide⟩) h) h = (⟨k, hk⟩, ⟨2, by decide⟩) := by rw [hs1]; apply Prod.ext <;> apply Fin.ext <;> simp only [G, c9SdpC3Group, c9P4, h] <;> omega
                exact hC _ h hh hm1i (by rw [hs1]; exact hm0i) (by rw [hs2]; exact hm2k)
              · let h : Fin 9 × Fin 3 := (⟨(i0 + 9 - i1) % 9, Nat.mod_lt _ (by decide)⟩, ⟨2, by decide⟩)
                have hh : G.mul h h ≠ G.one := by intro heq; have := congrArg (fun p => p.2.val) heq; dsimp only [G, c9SdpC3Group, h] at this; omega
                have hs1 : G.mul (⟨i0, hi0⟩, ⟨0, by decide⟩) h = (⟨k, hk⟩, ⟨2, by decide⟩) := by apply Prod.ext <;> apply Fin.ext <;> simp only [G, c9SdpC3Group, c9P4, h] <;> omega
                have hs2 : G.mul (G.mul (⟨i0, hi0⟩, ⟨0, by decide⟩) h) h = (⟨i1, hi1⟩, ⟨1, by decide⟩) := by rw [hs1]; apply Prod.ext <;> apply Fin.ext <;> simp only [G, c9SdpC3Group, c9P4, h] <;> omega
                exact hC _ h hh hm0i (by rw [hs1]; exact hm2k) (by rw [hs2]; exact hm1i)
        · have hpow : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
          have hm20 : m2.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (maskOfFin_lt _) hpow)
          rw [hm20]; rfl
      have hcert := c9SdpC3_certs_pure_kernel.1
      unfold verifyC9SdpProgLe8 at hcert; simp only [Bool.and_eq_true] at hcert
      rcases hcert with ⟨⟨horb, hchk3⟩, hchk4⟩
      let m0 := maskOfFin (fun i : Fin 9 => B (i, ⟨0, by decide⟩))
      have hm0_in : m0 ∈ (List.range 512).filter isC9CosetProgFree :=
        List.mem_filter.mpr ⟨List.mem_range.mpr (maskOfFin_lt _), hcoset_prog B hB ⟨0, by decide⟩⟩
      have hsz0_eq : popN 9 m0 = countFin (fun i => B (i, ⟨0, by decide⟩)) := popN_maskOfFin _
      have horb0 := List.all_eq_true.mp horb m0 hm0_in
      by_cases hle2 : popN 9 m0 ≤ 2
      · unfold countC9Sdp; omega
      · by_cases heq3 : popN 9 m0 = 3
        · by_cases hgt8 : countC9Sdp B ≤ 8
          · exact hgt8
          · exfalso
            split at horb0
            · omega
            · split at horb0
              · rw [List.any_eq_true] at horb0
                rcases horb0 with ⟨u, hu, ht⟩
                rw [List.any_eq_true] at ht
                rcases ht with ⟨t, _, hmap11⟩; simp only [beq_iff_eq] at hmap11
                obtain ⟨_, hCfree, hCcos, hCm0⟩ := haff_pres u t hu
                let C : Fin 9 × Fin 3 → Bool := fun p => B (⟨(c9Inv9 u * (p.1.val + 9 - t % 9)) % 9, Nat.mod_lt _ (by decide)⟩, p.2)
                let mC1 := maskOfFin (fun i : Fin 9 => C (i, ⟨1, by decide⟩))
                let mC2 := maskOfFin (fun i : Fin 9 => C (i, ⟨2, by decide⟩))
                have hs1 : popN 9 mC1 = 3 := by rw [popN_maskOfFin, hCcos]; unfold countC9Sdp at hgt8; omega
                have hs2 : popN 9 mC2 = 3 := by rw [popN_maskOfFin, hCcos]; unfold countC9Sdp at hgt8; omega
                have hmC1_in : mC1 ∈ ((List.range 512).filter isC9CosetProgFree).filter (fun m => popN 9 m == 3) :=
                  List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (maskOfFin_lt _), hcoset_prog C hCfree ⟨1, by decide⟩⟩, by simp [hs1]⟩
                have hmC2_in : mC2 ∈ (List.range 512).filter isC9CosetProgFree :=
                  List.mem_filter.mpr ⟨List.mem_range.mpr (maskOfFin_lt _), hcoset_prog C hCfree ⟨2, by decide⟩⟩
                have hcross := hcross_prog C hCfree; rw [hCm0, hmap11] at hcross
                have hres := List.all_eq_true.mp hchk3 mC1 hmC1_in; simp only [hs1] at hres
                by_cases hav : popN 9 (511 &&& (511 ^^^ c9ProgForb2 11 mC1)) < 3
                · have hle_av : popN 9 mC2 ≤ popN 9 (511 &&& (511 ^^^ c9ProgForb2 11 mC1)) := by
                    have hpop_le : ∀ k M1 M2, (∀ i < k, M1.testBit i = true → M2.testBit i = true) → popN k M1 ≤ popN k M2 := by
                      intro k M1 M2 hs; induction k with | zero => simp [popN] | succ k ih =>
                        simp only [popN]; have := ih (fun i hi => hs i (by omega))
                        cases hb1 : M1.testBit k with | false => simp; omega | true => simp [hs k (by omega) hb1]; omega
                    apply hpop_le 9; intro i hi hbi
                    have hf0 := nat_and_testBit_false (c9ProgForb2 11 mC1) mC2 i (by rw [Nat.and_comm]; exact hcross) hbi
                    have h511 : (511 : Nat).testBit i = true := by
                      have : (511 : Nat) = 2 ^ 9 - 1 := rfl; rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
                    simp [Nat.testBit_and, Nat.testBit_xor, h511, hf0]
                  omega
                · simp only [hav, ↓reduceIte] at hres
                  have hres2 := List.all_eq_true.mp hres mC2 hmC2_in
                  have hcondF : (decide (3 < 9 - 3 - 3) || decide (3 < 3)) = false := by decide
                  simp only [hs2, hcondF, Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at hres2; exact hres2 hcross
              · rename_i hne3; exact hne3 (beq_iff_eq.mpr heq3)
        · by_cases heq4 : popN 9 m0 = 4
          · by_cases hgt8 : countC9Sdp B ≤ 8
            · exact hgt8
            · exfalso
              split at horb0
              · omega
              · split at horb0
                · rename_i he3; exact heq3 (beq_iff_eq.mp he3)
                · split at horb0
                  · rw [List.any_eq_true] at horb0
                    rcases horb0 with ⟨u, hu, ht⟩
                    rw [List.any_eq_true] at ht
                    rcases ht with ⟨t, _, hmap27⟩; simp only [beq_iff_eq] at hmap27
                    obtain ⟨_, hCfree, hCcos, hCm0⟩ := haff_pres u t hu
                    let C : Fin 9 × Fin 3 → Bool := fun p => B (⟨(c9Inv9 u * (p.1.val + 9 - t % 9)) % 9, Nat.mod_lt _ (by decide)⟩, p.2)
                    let mC1 := maskOfFin (fun i : Fin 9 => C (i, ⟨1, by decide⟩))
                    let mC2 := maskOfFin (fun i : Fin 9 => C (i, ⟨2, by decide⟩))
                    have hs1_le4 : popN 9 mC1 ≤ 4 := by rw [popN_maskOfFin, hCcos]; omega
                    have hs2_le4 : popN 9 mC2 ≤ 4 := by rw [popN_maskOfFin, hCcos]; omega
                    have hs1_pos : 1 ≤ popN 9 mC1 := by rw [popN_maskOfFin, hCcos]; unfold countC9Sdp at hgt8; omega
                    have hs2_ge : 9 - 4 - popN 9 mC1 ≤ popN 9 mC2 := by rw [popN_maskOfFin, hCcos, popN_maskOfFin, hCcos]; unfold countC9Sdp at hgt8; omega
                    have hmC1_in : mC1 ∈ ((List.range 512).filter isC9CosetProgFree).filter (fun m => 1 ≤ popN 9 m) :=
                      List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (maskOfFin_lt _), hcoset_prog C hCfree ⟨1, by decide⟩⟩, by simp [hs1_pos]⟩
                    have hmC2_in : mC2 ∈ (List.range 512).filter isC9CosetProgFree :=
                      List.mem_filter.mpr ⟨List.mem_range.mpr (maskOfFin_lt _), hcoset_prog C hCfree ⟨2, by decide⟩⟩
                    have hcross := hcross_prog C hCfree; rw [hCm0, hmap27] at hcross
                    have hres := List.all_eq_true.mp hchk4 mC1 hmC1_in
                    by_cases hav : popN 9 (511 &&& (511 ^^^ c9ProgForb2 27 mC1)) < 9 - 4 - popN 9 mC1
                    · have hle_av : popN 9 mC2 ≤ popN 9 (511 &&& (511 ^^^ c9ProgForb2 27 mC1)) := by
                        have hpop_le : ∀ k M1 M2, (∀ i < k, M1.testBit i = true → M2.testBit i = true) → popN k M1 ≤ popN k M2 := by
                          intro k M1 M2 hs; induction k with | zero => simp [popN] | succ k ih =>
                            simp only [popN]; have := ih (fun i hi => hs i (by omega))
                            cases hb1 : M1.testBit k with | false => simp; omega | true => simp [hs k (by omega) hb1]; omega
                        apply hpop_le 9; intro i hi hbi
                        have hf0 := nat_and_testBit_false (c9ProgForb2 27 mC1) mC2 i (by rw [Nat.and_comm]; exact hcross) hbi
                        have h511 : (511 : Nat).testBit i = true := by
                          have : (511 : Nat) = 2 ^ 9 - 1 := rfl; rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
                        simp [Nat.testBit_and, Nat.testBit_xor, h511, hf0]
                      omega
                    · simp only [hav, ↓reduceIte] at hres
                      have hres2 := List.all_eq_true.mp hres mC2 hmC2_in
                      have hcondF : (popN 9 mC2 < 9 - 4 - popN 9 mC1 || 4 < popN 9 mC2) = false := by
                        cases hb : (popN 9 mC2 < 9 - 4 - popN 9 mC1 || 4 < popN 9 mC2)
                        · rfl
                        · simp only [Bool.or_eq_true, decide_eq_true_eq] at hb; omega
                      simp only [hcondF, Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at hres2; exact hres2 hcross
                  · rename_i hne4; exact hne4 (beq_iff_eq.mpr heq4)
          · exfalso; simp only [hle2, heq3, heq4, ↓reduceIte, beq_iff_eq] at horb0; exact Bool.noConfusion horb0
    let c0 := countFin (fun i => A (i, ⟨0, by decide⟩))
    let c1 := countFin (fun i => A (i, ⟨1, by decide⟩))
    let c2 := countFin (fun i => A (i, ⟨2, by decide⟩))
    by_cases h0 : c1 ≤ c0 ∧ c2 ≤ c0
    · exact hmax_case A hA h0.1 h0.2
    · by_cases h1 : c0 ≤ c1 ∧ c2 ≤ c1
      · have ⟨hcnt, hfree⟩ := hrot_pres ⟨1, by decide⟩; rw [← hcnt]
        have hperm : ∀ j : Fin 3,
            countFin (fun i : Fin 9 => A (G.mul (⟨0, by decide⟩, ⟨1, by decide⟩) (i, j))) =
            countFin (fun i : Fin 9 => A (i, ⟨(1 + j.val) % 3, Nat.mod_lt _ (by decide)⟩)) := by
          intro j
          apply countFin_bijection _ _ (fun i : Fin 9 => ⟨(4 * i.val) % 9, Nat.mod_lt _ (by decide)⟩)
            (fun a b heq => Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; have := a.isLt; have := b.isLt; omega))
            (fun y => ⟨⟨(7 * y.val) % 9, Nat.mod_lt _ (by decide)⟩, Fin.ext (by dsimp only; have := y.isLt; omega)⟩)
            (fun x => by
              congr 1; apply Prod.ext
              · apply Fin.ext; dsimp only [G, c9SdpC3Group, c9P4]; rw [Nat.zero_add]; rfl
              · apply Fin.ext; rfl)
        exact hmax_case _ hfree (by rw [hperm, hperm]; exact h1.2) (by rw [hperm, hperm]; exact h1.1)
      · have ⟨hcnt, hfree⟩ := hrot_pres ⟨2, by decide⟩; rw [← hcnt]
        have hperm : ∀ j : Fin 3,
            countFin (fun i : Fin 9 => A (G.mul (⟨0, by decide⟩, ⟨2, by decide⟩) (i, j))) =
            countFin (fun i : Fin 9 => A (i, ⟨(2 + j.val) % 3, Nat.mod_lt _ (by decide)⟩)) := by
          intro j
          apply countFin_bijection _ _ (fun i : Fin 9 => ⟨(7 * i.val) % 9, Nat.mod_lt _ (by decide)⟩)
            (fun a b heq => Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; have := a.isLt; have := b.isLt; omega))
            (fun y => ⟨⟨(4 * y.val) % 9, Nat.mod_lt _ (by decide)⟩, Fin.ext (by dsimp only; have := y.isLt; omega)⟩)
            (fun x => by
              congr 1; apply Prod.ext
              · apply Fin.ext; dsimp only [G, c9SdpC3Group, c9P4]; rw [Nat.zero_add]; rfl
              · apply Fin.ext; rfl)
        exact hmax_case _ hfree
          (by rw [hperm, hperm]; dsimp only [c0, c1, c2] at h0 h1; change countFin (fun i => A (i, ⟨0, by decide⟩)) ≤ countFin (fun i => A (i, ⟨2, by decide⟩)); omega)
          (by rw [hperm, hperm]; dsimp only [c0, c1, c2] at h0 h1; change countFin (fun i => A (i, ⟨1, by decide⟩)) ≤ countFin (fun i => A (i, ⟨2, by decide⟩)); omega)
private theorem c9SdpC3_eq_le_8 :
    ∀ A : Fin 9 × Fin 3 → Bool, Eq3APFreeDistinct c9SdpC3Group (fun x => A x = true) → countC9Sdp A ≤ 8 := by
    let G := c9SdpC3Group
    intro A hA
    have haut_pres : ∀ (u : Nat), u ∈ ([1, 2, 4, 5, 7, 8] : List Nat) →
        let C : Fin 9 × Fin 3 → Bool := fun p => A (⟨(c9Inv9 u * p.1.val) % 9, Nat.mod_lt _ (by decide)⟩, p.2)
        countC9Sdp C = countC9Sdp A ∧ Eq3APFreeDistinct G (fun x => C x = true) ∧
        maskOfFin (fun i : Fin 9 => C (i, ⟨0, by decide⟩)) =
          (List.range 9).foldl (fun acc i =>
            if (maskOfFin (fun x : Fin 9 => A (x, ⟨0, by decide⟩))).testBit i then acc ||| (1 <<< ((u * i) % 9)) else acc) 0 := by
      intro u hu
      let ψ : Fin 9 × Fin 3 → Fin 9 × Fin 3 := fun p => (⟨(c9Inv9 u * p.1.val) % 9, Nat.mod_lt _ (by decide)⟩, p.2)
      have hψ_inj : ∀ a b, ψ a = ψ b → a = b := by
        rintro ⟨⟨a1, ha1⟩, a2⟩ ⟨⟨b1, hb1⟩, b2⟩ heq
        have h1 := congrArg (fun p => p.1.val) heq; have h2 := congrArg Prod.snd heq
        dsimp only [ψ] at h1 h2; subst h2; apply Prod.ext <;> try rfl
        apply Fin.ext; dsimp only
        rcases (by simpa using hu : u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 5 ∨ u = 7 ∨ u = 8) with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [c9Inv9] at h1; omega)
      have hψ_hom : ∀ x y, ψ (G.mul x y) = G.mul (ψ x) (ψ y) := by
        rintro ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩⟩ ⟨⟨y1, hy1⟩, ⟨y2, hy2⟩⟩
        apply Prod.ext <;> try rfl
        apply Fin.ext; dsimp only [ψ, G, c9SdpC3Group]
        have hx2c : x2 = 0 ∨ x2 = 1 ∨ x2 = 2 := by omega
        rcases (by simpa using hu : u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 5 ∨ u = 7 ∨ u = 8) with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hx2c with rfl | rfl | rfl <;> (simp only [c9P4, c9Inv9]; omega)
      have hcos : ∀ j : Fin 3, countFin (fun i : Fin 9 => A (ψ (i, j))) = countFin (fun i : Fin 9 => A (i, j)) := by
        intro j
        exact countFin_bijection (fun i : Fin 9 => A (ψ (i, j))) (fun i : Fin 9 => A (i, j)) (fun i => (ψ (i, j)).1)
          (fun a b h => congrArg Prod.fst (hψ_inj (a, j) (b, j) (Prod.ext h rfl)))
          (fun y => ⟨⟨(u * y.val) % 9, Nat.mod_lt _ (by decide)⟩, Fin.ext (by
            dsimp only [ψ]; have hy := y.isLt
            rcases (by simpa using hu : u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 5 ∨ u = 7 ∨ u = 8) with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [c9Inv9]; omega))⟩)
          (fun _ => rfl)
      refine ⟨by unfold countC9Sdp; rw [hcos, hcos, hcos],
              fun x y z hxy hxz hyz heq hx hy hz => hA (ψ x) (ψ y) (ψ z)
                (fun h => hxy (hψ_inj _ _ h)) (fun h => hxz (hψ_inj _ _ h)) (fun h => hyz (hψ_inj _ _ h))
                (by rw [← hψ_hom, ← hψ_hom, heq]) hx hy hz, ?_⟩
      apply Nat.eq_of_testBit_eq; intro k
      have hfold_lt : ∀ (L : List Nat) (acc : Nat), acc < 2 ^ 9 →
          (L.foldl (fun a i => if (maskOfFin (fun x : Fin 9 => A (x, ⟨0, by decide⟩))).testBit i then a ||| (1 <<< ((u * i) % 9)) else a) acc) < 2 ^ 9 := by
        intro L; induction L with | nil => intro acc h; exact h | cons x xs ih =>
          intro acc hacc; simp only [List.foldl_cons]; apply ih; split
          · exact Nat.or_lt_two_pow hacc (by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide)))
          · exact hacc
      by_cases hk : k < 9
      · rw [maskOfFin_testBit _ ⟨k, hk⟩]
        have hbit_rhs : ∀ (L : List Nat) (acc : Nat),
            (L.foldl (fun a i => if (maskOfFin (fun x : Fin 9 => A (x, ⟨0, by decide⟩))).testBit i then a ||| (1 <<< ((u * i) % 9)) else a) acc).testBit k = true ↔
            acc.testBit k = true ∨ ∃ i ∈ L, (maskOfFin (fun x : Fin 9 => A (x, ⟨0, by decide⟩))).testBit i = true ∧ (u * i) % 9 = k := by
          intro L; induction L with | nil => intro acc; simp | cons x xs ih =>
            intro acc; simp only [List.foldl_cons, ih]; constructor
            · rintro (hacc | ⟨i, hi, hbi, hmod⟩)
              · cases hbx : (maskOfFin (fun z : Fin 9 => A (z, ⟨0, by decide⟩))).testBit x with
                | false => simp only [hbx, Bool.false_eq_true, ↓reduceIte] at hacc; left; exact hacc
                | true =>
                  simp only [hbx, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true] at hacc
                  rcases hacc with h1 | h2
                  · left; exact h1
                  · right; refine ⟨x, List.mem_cons_self .., hbx, ?_⟩
                    simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h2
                    cases hd : k - (u * x) % 9 with
                    | zero => omega
                    | succ r =>
                      have h2r := h2.2
                      rw [hd, Nat.testBit_succ] at h2r
                      change (0 : Nat).testBit r = true at h2r
                      rw [Nat.zero_testBit] at h2r; exact Bool.noConfusion h2r
              · right; exact ⟨i, List.mem_cons_of_mem x hi, hbi, hmod⟩
            · rintro (hacc | ⟨i, hi, hbi, hmod⟩)
              · left; cases hbx : (maskOfFin (fun z : Fin 9 => A (z, ⟨0, by decide⟩))).testBit x with
                | false => simp [hacc] | true => simp [Nat.testBit_or, hacc]
              · rcases List.mem_cons.mp hi with rfl | hmem
                · left; simp only [hbi, ↓reduceIte, Nat.testBit_or, hmod, Nat.testBit_shiftLeft]; simp
                · right; exact ⟨i, hmem, hbi, hmod⟩
        have hiff : A (ψ (⟨k, hk⟩, ⟨0, by decide⟩)) = true ↔
            ((List.range 9).foldl (fun a i => if (maskOfFin (fun x : Fin 9 => A (x, ⟨0, by decide⟩))).testBit i then a ||| (1 <<< ((u * i) % 9)) else a) 0).testBit k = true := by
          rw [hbit_rhs]; simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]; constructor
          · intro hAψ; let i0 := (c9Inv9 u * k) % 9; have hi0 : i0 < 9 := Nat.mod_lt _ (by decide)
            refine ⟨i0, List.mem_range.mpr hi0, by rw [maskOfFin_testBit _ ⟨i0, hi0⟩]; exact hAψ, ?_⟩
            dsimp only [i0]
            rcases (by simpa using hu : u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 5 ∨ u = 7 ∨ u = 8) with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [c9Inv9]; omega)
          · rintro ⟨i, hi, hbi, hmod⟩; have hilt : i < 9 := List.mem_range.mp hi; rw [maskOfFin_testBit _ ⟨i, hilt⟩] at hbi
            have heq_i : (⟨(c9Inv9 u * k) % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) = ⟨i, hilt⟩ := by
              apply Fin.ext
              rcases (by simpa using hu : u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 5 ∨ u = 7 ∨ u = 8) with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [c9Inv9]; omega)
            dsimp only [ψ]; rw [heq_i]; exact hbi
        cases hL : A (ψ (⟨k, hk⟩, ⟨0, by decide⟩)) <;>
        cases hR : ((List.range 9).foldl (fun a i => if (maskOfFin (fun x : Fin 9 => A (x, ⟨0, by decide⟩))).testBit i then a ||| (1 <<< ((u * i) % 9)) else a) 0).testBit k
        · exact hL
        · exact absurd (hiff.mpr hR) (by rw [hL]; decide)
        · exact absurd (hiff.mp hL) (by rw [hR]; decide)
        · exact hL
      · have hpow : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (maskOfFin_lt _) hpow),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hfold_lt _ 0 (by decide)) hpow)]
    have hcoset_eq : ∀ (C : Fin 9 × Fin 3 → Bool), Eq3APFreeDistinct G (fun x => C x = true) →
        ∀ j : Fin 3, isC9CosetEqFree j.val (maskOfFin (fun i : Fin 9 => C (i, j))) = true := by
      intro C hC j; unfold isC9CosetEqFree; rw [List.all_eq_true]; intro a ha; have halt : a < 9 := List.mem_range.mp ha
      cases hba : (maskOfFin (fun i : Fin 9 => C (i, j))).testBit a with
      | false => simp
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true]
        intro b hb; have hblt : b < 9 := List.mem_range.mp hb
        cases hbb : (maskOfFin (fun i : Fin 9 => C (i, j))).testBit b with
        | false => simp
        | true =>
          by_cases hab : a = b
          · simp [hab]
          · simp only [Bool.not_true, beq_false_of_ne hab, Bool.or_false, Bool.false_eq_true, ↓reduceIte, List.all_eq_true]
            intro c hc; have hclt : c < 9 := List.mem_range.mp hc
            cases hbc : (maskOfFin (fun i : Fin 9 => C (i, j))).testBit c with
            | false => simp
            | true =>
              by_cases hca : c = a
              · simp [hca]
              · by_cases hcb : c = b
                · simp [hcb]
                · simp only [Bool.not_true, beq_false_of_ne hca, beq_false_of_ne hcb, Bool.or_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne]
                  intro heq
                  rw [maskOfFin_testBit _ ⟨a, halt⟩] at hba; rw [maskOfFin_testBit _ ⟨b, hblt⟩] at hbb; rw [maskOfFin_testBit _ ⟨c, hclt⟩] at hbc
                  have hmul : G.mul (⟨a, halt⟩, j) (⟨c, hclt⟩, j) = G.mul (⟨b, hblt⟩, j) (⟨b, hblt⟩, j) := by
                    apply Prod.ext <;> try rfl
                    apply Fin.ext; exact heq
                  exact hC (⟨a, halt⟩, j) (⟨b, hblt⟩, j) (⟨c, hclt⟩, j)
                    (fun h => hab (congrArg (fun p => p.1.val) h))
                    (fun h => hca (congrArg (fun p => p.1.val) h).symm)
                    (fun h => hcb (congrArg (fun p => p.1.val) h).symm) hmul hba hbb hbc
    have hcross_eq : ∀ (C : Fin 9 × Fin 3 → Bool), Eq3APFreeDistinct G (fun x => C x = true) →
        (maskOfFin (fun i => C (i, ⟨2, by decide⟩)) &&&
          c9EqForb2 (maskOfFin (fun i => C (i, ⟨0, by decide⟩))) (maskOfFin (fun i => C (i, ⟨1, by decide⟩)))) = 0 := by
      intro C hC
      let m0 := maskOfFin (fun i : Fin 9 => C (i, ⟨0, by decide⟩))
      let m1 := maskOfFin (fun i : Fin 9 => C (i, ⟨1, by decide⟩))
      let m2 := maskOfFin (fun i : Fin 9 => C (i, ⟨2, by decide⟩))
      apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and, Nat.zero_testBit]
      by_cases hk : k < 9
      · cases hm2k : m2.testBit k with
        | false => simp
        | true =>
          simp only [Bool.true_and]; rw [maskOfFin_testBit _ ⟨k, hk⟩] at hm2k
          cases hf2k : (c9EqForb2 m0 m1).testBit k with
          | false => rfl
          | true =>
            exfalso
            have hpack : ∃ i0 < 9, ∃ i1 < 9, m0.testBit i0 = true ∧ m1.testBit i1 = true ∧
                (k = (5 * i1 + 8 * i0) % 9 ∨ k = (5 * i1 + 2 * i0) % 9 ∨ k = (5 * i0 + 2 * i1) % 9 ∨
                 k = (2 * i0 + 2 * i1) % 9 ∨ k = (8 * i0 + 8 * i1) % 9 ∨ k = (8 * i1 + 5 * i0) % 9) := by
              have h2 : ∀ (L0 : List Nat) (acc : Nat),
                  (L0.foldl (fun acc i0 =>
                    if !m0.testBit i0 then acc
                    else (List.range 9).foldl (fun acc2 i1 =>
                      if !m1.testBit i1 then acc2
                      else acc2 ||| (1 <<< ((5 * i1 + 8 * i0) % 9)) ||| (1 <<< ((5 * i1 + 2 * i0) % 9)) |||
                           (1 <<< ((5 * i0 + 2 * i1) % 9)) ||| (1 <<< ((2 * i0 + 2 * i1) % 9)) |||
                           (1 <<< ((8 * i0 + 8 * i1) % 9)) ||| (1 <<< ((8 * i1 + 5 * i0) % 9))) acc) acc).testBit k = true →
                  acc.testBit k = true ∨ ∃ i0 ∈ L0, ∃ i1 ∈ List.range 9, m0.testBit i0 = true ∧ m1.testBit i1 = true ∧
                    (k = (5 * i1 + 8 * i0) % 9 ∨ k = (5 * i1 + 2 * i0) % 9 ∨ k = (5 * i0 + 2 * i1) % 9 ∨
                     k = (2 * i0 + 2 * i1) % 9 ∨ k = (8 * i0 + 8 * i1) % 9 ∨ k = (8 * i1 + 5 * i0) % 9) := by
                intro L0; induction L0 with | nil => intro acc h; left; exact h | cons i0 ts ih0 =>
                  intro acc h; simp only [List.foldl_cons] at h
                  rcases ih0 _ h with hacc | ⟨a, ha, b, hb, hma, hmb, hor⟩
                  · cases hm0i : m0.testBit i0 with
                    | false => simp only [hm0i, Bool.not_false, ↓reduceIte] at hacc; left; exact hacc
                    | true =>
                      simp only [hm0i, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hacc
                      have hin : ∀ (L1 : List Nat) (acc2 : Nat),
                          (L1.foldl (fun a i1 =>
                            if !m1.testBit i1 then a
                            else a ||| (1 <<< ((5 * i1 + 8 * i0) % 9)) ||| (1 <<< ((5 * i1 + 2 * i0) % 9)) |||
                                 (1 <<< ((5 * i0 + 2 * i1) % 9)) ||| (1 <<< ((2 * i0 + 2 * i1) % 9)) |||
                                 (1 <<< ((8 * i0 + 8 * i1) % 9)) ||| (1 <<< ((8 * i1 + 5 * i0) % 9))) acc2).testBit k = true →
                          acc2.testBit k = true ∨ ∃ i1 ∈ L1, m1.testBit i1 = true ∧
                            (k = (5 * i1 + 8 * i0) % 9 ∨ k = (5 * i1 + 2 * i0) % 9 ∨ k = (5 * i0 + 2 * i1) % 9 ∨
                             k = (2 * i0 + 2 * i1) % 9 ∨ k = (8 * i0 + 8 * i1) % 9 ∨ k = (8 * i1 + 5 * i0) % 9) := by
                        intro L1; induction L1 with | nil => intro a h'; left; exact h' | cons i1 rs ih1 =>
                          intro a h'; simp only [List.foldl_cons] at h'
                          rcases ih1 _ h' with ha' | ⟨b, hb, hmb, hor⟩
                          · cases hm1i : m1.testBit i1 with
                            | false => simp only [hm1i, Bool.not_false, ↓reduceIte] at ha'; left; exact ha'
                            | true =>
                              simp only [hm1i, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true] at ha'
                              have h1l : ∀ a' : Nat, ((1 <<< a') : Nat).testBit k = true → k = a' := by
                                intro a' ht; simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at ht
                                cases hd : k - a' with | zero => omega | succ r => rw [hd] at ht; simp [Nat.testBit_succ] at ht
                              rcases ha' with (((((ha1 | b1) | b2) | b3) | b4) | b5) | b6
                              · left; exact ha1
                              · right; exact ⟨i1, List.mem_cons_self .., hm1i, Or.inl (h1l _ b1)⟩
                              · right; exact ⟨i1, List.mem_cons_self .., hm1i, Or.inr (Or.inl (h1l _ b2))⟩
                              · right; exact ⟨i1, List.mem_cons_self .., hm1i, Or.inr (Or.inr (Or.inl (h1l _ b3)))⟩
                              · right; exact ⟨i1, List.mem_cons_self .., hm1i, Or.inr (Or.inr (Or.inr (Or.inl (h1l _ b4))))⟩
                              · right; exact ⟨i1, List.mem_cons_self .., hm1i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h1l _ b5)))))⟩
                              · right; exact ⟨i1, List.mem_cons_self .., hm1i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h1l _ b6)))))⟩
                          · right; exact ⟨b, List.mem_cons_of_mem i1 hb, hmb, hor⟩
                      rcases hin (List.range 9) acc hacc with hacc' | ⟨i1, hi1, hm1i, hor⟩
                      · left; exact hacc'
                      · right; exact ⟨i0, List.mem_cons_self .., i1, hi1, hm0i, hm1i, hor⟩
                  · right; exact ⟨a, List.mem_cons_of_mem i0 ha, b, hb, hma, hmb, hor⟩
              rcases h2 (List.range 9) 0 hf2k with h0 | ⟨i0, hi0, i1, hi1, hm0i, hm1i, hor⟩
              · simp at h0
              · exact ⟨i0, List.mem_range.mp hi0, i1, List.mem_range.mp hi1, hm0i, hm1i, hor⟩
            rcases hpack with ⟨i0, hi0, i1, hi1, hm0i, hm1i, hor⟩
            rw [maskOfFin_testBit _ ⟨i0, hi0⟩] at hm0i; rw [maskOfFin_testBit _ ⟨i1, hi1⟩] at hm1i
            rcases hor with h1 | h2 | h3 | h4 | h5 | h6
            · exact hC (⟨i0, hi0⟩, ⟨0, by decide⟩) (⟨i1, hi1⟩, ⟨1, by decide⟩) (⟨k, hk⟩, ⟨2, by decide⟩) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by apply Prod.ext <;> apply Fin.ext <;> simp only [G, c9SdpC3Group, c9P4] <;> omega) hm0i hm1i hm2k
            · exact hC (⟨k, hk⟩, ⟨2, by decide⟩) (⟨i1, hi1⟩, ⟨1, by decide⟩) (⟨i0, hi0⟩, ⟨0, by decide⟩) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by apply Prod.ext <;> apply Fin.ext <;> simp only [G, c9SdpC3Group, c9P4] <;> omega) hm2k hm1i hm0i
            · exact hC (⟨i1, hi1⟩, ⟨1, by decide⟩) (⟨i0, hi0⟩, ⟨0, by decide⟩) (⟨k, hk⟩, ⟨2, by decide⟩) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by apply Prod.ext <;> apply Fin.ext <;> simp only [G, c9SdpC3Group, c9P4] <;> omega) hm1i hm0i hm2k
            · exact hC (⟨k, hk⟩, ⟨2, by decide⟩) (⟨i0, hi0⟩, ⟨0, by decide⟩) (⟨i1, hi1⟩, ⟨1, by decide⟩) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by apply Prod.ext <;> apply Fin.ext <;> simp only [G, c9SdpC3Group, c9P4] <;> omega) hm2k hm0i hm1i
            · exact hC (⟨i0, hi0⟩, ⟨0, by decide⟩) (⟨k, hk⟩, ⟨2, by decide⟩) (⟨i1, hi1⟩, ⟨1, by decide⟩) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by apply Prod.ext <;> apply Fin.ext <;> simp only [G, c9SdpC3Group, c9P4] <;> omega) hm0i hm2k hm1i
            · exact hC (⟨i1, hi1⟩, ⟨1, by decide⟩) (⟨k, hk⟩, ⟨2, by decide⟩) (⟨i0, hi0⟩, ⟨0, by decide⟩) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by apply Prod.ext <;> apply Fin.ext <;> simp only [G, c9SdpC3Group, c9P4] <;> omega) hm1i hm2k hm0i
      · have hpow : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        have hm20 : m2.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (maskOfFin_lt _) hpow)
        rw [hm20]; rfl
    obtain ⟨hcap1, hcap2, hpairs⟩ := c9SdpEqCert_unpack
    by_cases hle8 : countC9Sdp A ≤ 8
    · exact hle8
    · exfalso
      let m0 := maskOfFin (fun i : Fin 9 => A (i, ⟨0, by decide⟩))
      let img (u : Nat) : Nat := (List.range 9).foldl (fun acc i => if m0.testBit i then acc ||| (1 <<< ((u * i) % 9)) else acc) 0
      have hex_min : ∃ u0 ∈ ([1, 2, 4, 5, 7, 8] : List Nat), ∀ u ∈ ([1, 2, 4, 5, 7, 8] : List Nat), img u0 ≤ img u := by
        have hfind : ∀ (L : List Nat), L ≠ [] → ∃ u0 ∈ L, ∀ u ∈ L, img u0 ≤ img u := by
          intro L; induction L with
          | nil => intro h; exact absurd rfl h
          | cons a t ih =>
            intro _; cases t with
            | nil => exact ⟨a, List.mem_cons_self .., fun u hu => by simp at hu; subst hu; exact Nat.le_refl _⟩
            | cons b bs =>
              obtain ⟨u1, hu1, hmin1⟩ := ih (List.cons_ne_nil b bs)
              by_cases hle : img a ≤ img u1
              · exact ⟨a, List.mem_cons_self .., fun u hu => by rcases List.mem_cons.mp hu with rfl | hm; exact Nat.le_refl _; exact Nat.le_trans hle (hmin1 u hm)⟩
              · exact ⟨u1, List.mem_cons_of_mem a hu1, fun u hu => by rcases List.mem_cons.mp hu with rfl | hm; omega; exact hmin1 u hm⟩
        exact hfind [1, 2, 4, 5, 7, 8] (by decide)
      rcases hex_min with ⟨u0, hu0, hmin0⟩
      obtain ⟨hcntC, hCfree, hCm0⟩ := haut_pres u0 hu0
      let C : Fin 9 × Fin 3 → Bool := fun p => A (⟨(c9Inv9 u0 * p.1.val) % 9, Nat.mod_lt _ (by decide)⟩, p.2)
      let mC0 := maskOfFin (fun i : Fin 9 => C (i, ⟨0, by decide⟩))
      let mC1 := maskOfFin (fun i : Fin 9 => C (i, ⟨1, by decide⟩))
      let mC2 := maskOfFin (fun i : Fin 9 => C (i, ⟨2, by decide⟩))
      have hmC0_can : ([1, 2, 4, 5, 7, 8] : List Nat).all (fun u =>
          mC0 ≤ (List.range 9).foldl (fun acc i => if mC0.testBit i then acc ||| (1 <<< ((u * i) % 9)) else acc) 0) = true := by
        rw [List.all_eq_true]; intro u hu; simp only [decide_eq_true_eq]
        let u' := (u * u0) % 9
        have hu'_mem : u' ∈ ([1, 2, 4, 5, 7, 8] : List Nat) := by
          rcases (by simpa using hu : u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 5 ∨ u = 7 ∨ u = 8) with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases (by simpa using hu0 : u0 = 1 ∨ u0 = 2 ∨ u0 = 4 ∨ u0 = 5 ∨ u0 = 7 ∨ u0 = 8) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hcomp : (List.range 9).foldl (fun acc i => if mC0.testBit i then acc ||| (1 <<< ((u * i) % 9)) else acc) 0 = img u' := by
          have ⟨_, _, hCm'⟩ := haut_pres u' hu'_mem
          have hC_u : (List.range 9).foldl (fun acc i => if mC0.testBit i then acc ||| (1 <<< ((u * i) % 9)) else acc) 0 =
              maskOfFin (fun i : Fin 9 => C (⟨(c9Inv9 u * i.val) % 9, Nat.mod_lt _ (by decide)⟩, ⟨0, by decide⟩)) := by
            apply Nat.eq_of_testBit_eq; intro k
            have hlt1 : ∀ (M w : Nat) (L : List Nat) (acc : Nat), acc < 2 ^ 9 →
                (L.foldl (fun a i => if M.testBit i then a ||| (1 <<< ((w * i) % 9)) else a) acc) < 2 ^ 9 := by
              intro M w L; induction L with | nil => intro acc h; exact h | cons x xs ih =>
                intro acc hacc; simp only [List.foldl_cons]; apply ih; split
                · exact Nat.or_lt_two_pow hacc (by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide)))
                · exact hacc
            by_cases hk : k < 9
            · rw [maskOfFin_testBit _ ⟨k, hk⟩]
              have hbit_gen : ∀ (M w : Nat) (L : List Nat) (acc : Nat),
                  (L.foldl (fun a i => if M.testBit i then a ||| (1 <<< ((w * i) % 9)) else a) acc).testBit k = true ↔
                  acc.testBit k = true ∨ ∃ i ∈ L, M.testBit i = true ∧ (w * i) % 9 = k := by
                intro M w L; induction L with | nil => intro acc; simp | cons x xs ih =>
                  intro acc; simp only [List.foldl_cons, ih]; constructor
                  · rintro (hacc | ⟨i, hi, hbi, hmod⟩)
                    · cases hbx : M.testBit x with
                      | false => simp only [hbx, Bool.false_eq_true, ↓reduceIte] at hacc; left; exact hacc
                      | true =>
                        simp only [hbx, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true] at hacc
                        rcases hacc with h1 | h2
                        · left; exact h1
                        · right; refine ⟨x, List.mem_cons_self .., hbx, ?_⟩
                          simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h2
                          cases hd : k - (w * x) % 9 with
                          | zero => omega
                          | succ r =>
                            have h2r := h2.2
                            rw [hd, Nat.testBit_succ] at h2r
                            change (0 : Nat).testBit r = true at h2r
                            rw [Nat.zero_testBit] at h2r; exact Bool.noConfusion h2r
                    · right; exact ⟨i, List.mem_cons_of_mem x hi, hbi, hmod⟩
                  · rintro (hacc | ⟨i, hi, hbi, hmod⟩)
                    · left; cases hbx : M.testBit x with | false => simp [hacc] | true => simp [Nat.testBit_or, hacc]
                    · rcases List.mem_cons.mp hi with rfl | hmem
                      · left; simp only [hbi, ↓reduceIte, Nat.testBit_or, hmod, Nat.testBit_shiftLeft]; simp
                      · right; exact ⟨i, hmem, hbi, hmod⟩
              have hiff : ((List.range 9).foldl (fun a i => if mC0.testBit i then a ||| (1 <<< ((u * i) % 9)) else a) 0).testBit k = true ↔
                  C (⟨(c9Inv9 u * k) % 9, Nat.mod_lt _ (by decide)⟩, ⟨0, by decide⟩) = true := by
                rw [hbit_gen]; simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]; constructor
                · rintro ⟨i, hi, hbi, hmod⟩; have hilt : i < 9 := List.mem_range.mp hi; rw [maskOfFin_testBit _ ⟨i, hilt⟩] at hbi
                  have heq_i : (⟨(c9Inv9 u * k) % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9) = ⟨i, hilt⟩ := by
                    apply Fin.ext
                    rcases (by simpa using hu : u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 5 ∨ u = 7 ∨ u = 8) with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [c9Inv9]; omega)
                  rw [heq_i]; exact hbi
                · intro hCk; let i0 := (c9Inv9 u * k) % 9; have hi0 : i0 < 9 := Nat.mod_lt _ (by decide)
                  refine ⟨i0, List.mem_range.mpr hi0, by rw [maskOfFin_testBit _ ⟨i0, hi0⟩]; exact hCk, ?_⟩
                  dsimp only [i0]
                  rcases (by simpa using hu : u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 5 ∨ u = 7 ∨ u = 8) with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [c9Inv9]; omega)
              cases hL : ((List.range 9).foldl (fun a i => if mC0.testBit i then a ||| (1 <<< ((u * i) % 9)) else a) 0).testBit k <;>
              cases hR : C (⟨(c9Inv9 u * k) % 9, Nat.mod_lt _ (by decide)⟩, ⟨0, by decide⟩)
              · rfl
              · exact absurd (hiff.mpr hR) (by rw [hL]; decide)
              · exact absurd (hiff.mp hL) (by rw [hR]; decide)
              · rfl
            · have hpow : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
              rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hlt1 _ _ _ 0 (by decide)) hpow),
                  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (maskOfFin_lt _) hpow)]
          rw [hC_u]
          have hCm'_eq : img u' = maskOfFin (fun i : Fin 9 => A (⟨(c9Inv9 u' * i.val) % 9, Nat.mod_lt _ (by decide)⟩, ⟨0, by decide⟩)) :=
            hCm'.symm
          rw [hCm'_eq]
          have hfun : (fun i : Fin 9 => C (⟨(c9Inv9 u * i.val) % 9, Nat.mod_lt _ (by decide)⟩, ⟨0, by decide⟩)) =
              (fun i : Fin 9 => A (⟨(c9Inv9 u' * i.val) % 9, Nat.mod_lt _ (by decide)⟩, ⟨0, by decide⟩)) := by
            funext i; dsimp only [C]; congr 1; apply Prod.ext <;> try rfl
            apply Fin.ext; dsimp only [u']; exact c9Inv9_mul_inv hu hu0 i.isLt
          rw [hfun]
        have hC0_img : mC0 = img u0 := hCm0
        rw [hcomp, hC0_img]; exact hmin0 u' hu'_mem
      have hmC0_base : mC0 ∈ c9CosetEqList 0 :=
        mem_c9CosetEqList (maskOfFin_lt _) (hcoset_eq C hCfree ⟨0, by decide⟩)
      have hmC1_in : mC1 ∈ c9CosetEqList 1 :=
        mem_c9CosetEqList (maskOfFin_lt _) (hcoset_eq C hCfree ⟨1, by decide⟩)
      have hmC2_in : mC2 ∈ c9CosetEqList 2 :=
        mem_c9CosetEqList (maskOfFin_lt _) (hcoset_eq C hCfree ⟨2, by decide⟩)
      have h1le4 : popN 9 mC1 ≤ 4 := hcap1 mC1 hmC1_in
      have h2le4 : popN 9 mC2 ≤ 4 := hcap2 mC2 hmC2_in
      have hsumC : popN 9 mC0 + popN 9 mC1 + popN 9 mC2 = countC9Sdp A := by
        rw [← hcntC]; unfold countC9Sdp; simp only [mC0, mC1, mC2, C, popN_maskOfFin]
      have hs0_pos : 1 ≤ popN 9 mC0 := by omega
      have hmC0_in : mC0 ∈ c9CanCoset0Eq :=
        mem_c9CanCoset0Eq hmC0_base (by unfold c9IsCan0; exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hs0_pos, hmC0_can⟩)
      have hnot_lt9 : ¬ (popN 9 mC0 + popN 9 mC1 + 4 < 9) := by omega
      have hcross := hcross_eq C hCfree
      by_cases hav : popN 9 (511 &&& (511 ^^^ c9EqForb2 mC0 mC1)) < 9 - popN 9 mC0 - popN 9 mC1
      · have hle_av : popN 9 mC2 ≤ popN 9 (511 &&& (511 ^^^ c9EqForb2 mC0 mC1)) := by
          have hpop_le : ∀ k M1 M2, (∀ i < k, M1.testBit i = true → M2.testBit i = true) → popN k M1 ≤ popN k M2 := by
            intro k M1 M2 hs; induction k with | zero => simp [popN] | succ k ih =>
              simp only [popN]; have := ih (fun i hi => hs i (by omega))
              cases hb1 : M1.testBit k with | false => simp; omega | true => simp [hs k (by omega) hb1]; omega
          apply hpop_le 9; intro i hi hbi
          have hf0 := nat_and_testBit_false (c9EqForb2 mC0 mC1) mC2 i (by rw [Nat.and_comm]; exact hcross) hbi
          have h511 : (511 : Nat).testBit i = true := by
            have : (511 : Nat) = 2 ^ 9 - 1 := rfl; rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
          simp [Nat.testBit_and, Nat.testBit_xor, h511, hf0]
        omega
      · exact hpairs mC0 hmC0_in mC1 hmC1_in hnot_lt9 hav mC2 hmC2_in (by omega) hcross

/-- **GROUP 7 (`C_9 ⋊ C_3`, `|G| = 27` — EXACT `prog = 8, eq_dist = 8, eq_nc = 8`):** -/
theorem exact_C9_sdp_C3 :
    let G := c9SdpC3Group
    let W8 : Fin 9 × Fin 3 → Bool := fun p =>
      (p.1.val == 0 || p.1.val == 1 || p.1.val == 3 || p.1.val == 4) && (p.2.val == 0 || p.2.val == 1)
    (countC9Sdp W8 = 8 ∧
     Prog3APFree G (fun x => W8 x = true) ∧
     Eq3APFreeDistinct G (fun x => W8 x = true) ∧
     Eq3APFreeNonConst G (fun x => W8 x = true)) ∧
    (∀ A : Fin 9 × Fin 3 → Bool, Prog3APFree G (fun x => A x = true) → countC9Sdp A ≤ 8) ∧
    (∀ A : Fin 9 × Fin 3 → Bool, Eq3APFreeDistinct G (fun x => A x = true) → countC9Sdp A ≤ 8) ∧
    (∀ A : Fin 9 × Fin 3 → Bool, Eq3APFreeNonConst G (fun x => A x = true) → countC9Sdp A ≤ 8) := by
  intro G W8
  let LW : List (Fin 9 × Fin 3) :=
    ((List.finRange 9).flatMap fun i => (List.finRange 3).map fun j => (i, j)).filter W8
  have hWmem : ∀ u, W8 u = true → u ∈ LW := by
    rintro ⟨i, j⟩ hw; exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩, hw⟩
  have hW_prog : Prog3APFree G (fun x => W8 x = true) := by
    have hok : LW.all (fun g => LW.all (fun x =>
        let h := G.mul (G.inv g) x
        if G.mul h h == G.one then true else !W8 (G.mul x h))) = true := by decide +kernel
    intro g h hh h1 h2 h3
    have hsub := List.all_eq_true.mp (List.all_eq_true.mp hok g (hWmem g h1)) (G.mul g h) (hWmem _ h2)
    have hrec : G.mul (G.inv g) (G.mul g h) = h := by rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]
    simp only [hrec, beq_iff_eq, hh, ↓reduceIte, Bool.not_eq_true'] at hsub
    rw [h3] at hsub; exact Bool.noConfusion hsub
  have hW_eqnc : Eq3APFreeNonConst G (fun x => W8 x = true) := by
    have hok : LW.all (fun x => LW.all (fun y => LW.all (fun z =>
        if x == y && y == z then true else G.mul x z != G.mul y y))) = true := by decide +kernel
    intro x y z hnc heq hx hy hz
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hok x (hWmem x hx)) y (hWmem y hy)) z (hWmem z hz)
    have hf : (x == y && y == z) = false := by
      cases hb : (x == y && y == z)
      · rfl
      · simp only [Bool.and_eq_true, beq_iff_eq] at hb; exact absurd hb hnc
    simp only [hf, Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at h1; exact h1 heq
  have hW_eqdist : Eq3APFreeDistinct G (fun x => W8 x = true) :=
    fun x y z hxy _ _ heq hx hy hz => hW_eqnc x y z (fun h => hxy h.1) heq hx hy hz
  refine ⟨⟨by decide +kernel, hW_prog, hW_eqdist, hW_eqnc⟩, c9SdpC3_prog_le_8, c9SdpC3_eq_le_8,
          fun A hA => c9SdpC3_eq_le_8 A (fun x y z hxy _ _ heq hx hy hz => hA x y z (fun h => hxy h.1) heq hx hy hz)⟩

end LinearFrontier.P2NonAbelian
