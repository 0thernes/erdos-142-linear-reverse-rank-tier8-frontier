/-
  Pillar 6 — Degree-4 Round-3 Sherali–Adams (SA_R3) Exact Separation & Pure 4-Atom 1/2 Barrier
  ============================================================================================
  1. Unconditional All-N Pure 4-Atom Barrier Theorem (`∀ N : Nat`):
     The closed-form symmetric pseudo-distribution `(y_∅, y_1, y_2, y_3, y_4) = (6, 3, 1, 0, 0)`
     (scaled by `D = 6`, i.e., `(1, 1/2, 1/6, 0, 0)`) satisfies EVERY degree-4 Sherali–Adams
     4-atom constraint `atom4(T, m) ≥ 0` AND all 3-AP vanishing constraints `y_S = 0` on
     3-AP-containing `S`, yet achieves objective `∑_{i=0}^{N-1} y_{i} / D = N / 2` for EVERY `N`!
     Thus pure 4-atoms alone CANNOT break the `1/2` Roth density barrier at ANY finite `N`.
  2. Strict Polytope Separation (`SA_R3 ⊊ PureAtom4`):
     The exact same `(1, 1/2, 1/6, 0, 0)` distribution violates the degree-3 3-AP-lifted
     inequality `ap2([0, 1, 2], [3, 4], m = 3)` (`(2 - x_0 - x_1 - x_2)(1 - x_3)(1 - x_4) ≥ 0`)
     with value `-1/6 < 0`.
  3. Kernel-Verified Round-3 Dual Certificate at `N = 17` Strictly Beating Round-2 `SA_R2(17)`:
     490-term exact integer dual certificate (`atom4` + `ap2`) verified purely in Lean's kernel
     proving for EVERY `SAR3Feasible 17 D y` (`0 < D`):
       `1_250_000 * (∑_{i=0}^{16} y [i]) ≤ 10_350_149 * D`
     i.e. `SA_R3(17) ≤ 10_350_149 / 1_250_000 = 8.28011920 < 8.2863237 = SA_R2(17) < 8.5 = 17/2`!
  4. Unconditional All-N Asymptotic Subadditivity (`∀ N : Nat`):
       `1_250_000 * (∑_{i=0}^{N-1} y [i]) ≤ (10_350_149 * (N / 17) + 1_250_000 * (N % 17)) * D`
     yielding `limsup SA_R3(N)/N ≤ 10_350_149 / 21_250_000 < 0.487066 < 1/2`!
  5. Soundness / Non-Vacuity: Every 3-AP-free indicator `A : Nat → Bool` induces a `D = 1`
     `SAR3Feasible N 1` distribution, so `SA_R3(N) ≥ r_3(N)` unconditionally.

  Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero floats.
  Axioms: strictly `⊆ [propext, Quot.sound]`.
-/

namespace LinearFrontier.P6SheraliAdamsR3

/-! ## Canonical Subset Encoding & Degree-4 Pseudo-Distributions -/

def insertUniq (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a :: t =>
      if x < a then x :: a :: t
      else if x == a then a :: t
      else a :: insertUniq x t

def normSub : List Nat → List Nat
  | [] => []
  | a :: t => insertUniq a (normSub t)

def has3APSub (S : List Nat) : Bool :=
  S.any (fun a => S.any (fun b => a < b && S.contains (2 * b - a)))

def evalY (y : List Nat → Int) (S : List Nat) : Int :=
  if has3APSub S then 0 else y (normSub S)

def prodAtom (y : List Nat → Int) (P : List Nat) : List Nat → Int
  | [] => evalY y P
  | q :: qs => prodAtom y P qs - prodAtom y (insertUniq q P) qs

def atom4Val (y : List Nat → Int) (a b c d m : Nat) : Int :=
  let P0 : List Nat := []
  let (P1, Q1) := if m % 2 == 1 then (insertUniq a P0, []) else (P0, [a])
  let (P2, Q2) := if (m / 2) % 2 == 1 then (insertUniq b P1, Q1) else (P1, b :: Q1)
  let (P3, Q3) := if (m / 4) % 2 == 1 then (insertUniq c P2, Q2) else (P2, c :: Q2)
  let (P4, Q4) := if (m / 8) % 2 == 1 then (insertUniq d P3, Q3) else (P3, d :: Q3)
  prodAtom y P4 Q4

def ap2Val (y : List Nat → Int) (a b c u v m : Nat) : Int :=
  let (P1, Q1) := if (m / 2) % 2 == 0 then ([u], []) else ([], [u])
  let (P2, Q2) := if m % 2 == 0 then (insertUniq v P1, Q1) else (P1, v :: Q1)
  2 * prodAtom y P2 Q2 - prodAtom y (insertUniq a P2) Q2 -
    prodAtom y (insertUniq b P2) Q2 - prodAtom y (insertUniq c P2) Q2

structure PureAtom4Feasible (N : Nat) (D : Int) (y : List Nat → Int) : Prop where
  posD : 0 < D
  norm_empty : y [] = D
  bounds : ∀ S, 0 ≤ y S ∧ y S ≤ D
  zero_3ap : ∀ S, has3APSub S = true → y S = 0
  atom4_nonneg : ∀ a b c d m,
    a < b → b < c → c < d → d < N → m < 16 → 0 ≤ atom4Val y a b c d m

structure SAR3Feasible (N : Nat) (D : Int) (y : List Nat → Int) extends PureAtom4Feasible N D y where
  ap2_nonneg : ∀ a b c u v m,
    a < b → b < c → c < N → b - a = c - b →
    u < v → v < N → u ≠ a → u ≠ b → u ≠ c → v ≠ a → v ≠ b → v ≠ c →
    m < 4 → 0 ≤ ap2Val y a b c u v m

def saObj (N : Nat) (y : List Nat → Int) : Int :=
  ((List.range N).map (fun i => y [i])).sum

/-! ## Part 1: Soundness / Non-Vacuity (Every 3-AP-Free Set is `SAR3Feasible N 1`) -/

def indDist (A : Nat → Bool) (S : List Nat) : Int :=
  if S.all A then 1 else 0

private theorem all_insertUniq (A : Nat → Bool) (x : Nat) (L : List Nat) :
    (insertUniq x L).all A = (A x && L.all A) := by
  induction L with
  | nil => simp [insertUniq]
  | cons a t ih =>
    unfold insertUniq
    split
    · simp
    · split
      · next heq =>
        have hxa : x = a := beq_iff_eq.mp heq
        subst hxa
        simp only [List.all_cons]
        cases A x <;> simp
      · simp only [List.all_cons, ih]
        cases A a <;> cases A x <;> simp

private theorem all_normSub (A : Nat → Bool) (S : List Nat) :
    (normSub S).all A = S.all A := by
  induction S with
  | nil => rfl
  | cons x t ih => simp only [normSub, all_insertUniq, ih, List.all_cons]

private theorem indDist_insertUniq (A : Nat → Bool) (x : Nat) (P : List Nat) :
    indDist A (insertUniq x P) = (if A x then 1 else 0) * indDist A P := by
  unfold indDist
  rw [all_insertUniq]
  cases A x <;> cases P.all A <;> rfl

private theorem prodAtom_indDist (A : Nat → Bool)
    (hfree : ∀ a d, 0 < d → ¬ (A a = true ∧ A (a + d) = true ∧ A (a + 2 * d) = true))
    (P Q : List Nat) :
    prodAtom (indDist A) P Q =
      indDist A P * (Q.map (fun q => if A q then (0 : Int) else 1)).prod := by
  have heval : ∀ S, evalY (indDist A) S = indDist A S := by
    intro S
    unfold evalY
    split
    · next h3 =>
      unfold indDist
      cases hall : S.all A with
      | false => rfl
      | true =>
        exfalso
        simp only [has3APSub, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h3
        rcases h3 with ⟨a, ha, b, hb, hlt, hc⟩
        have hA := List.all_eq_true.mp hall
        apply hfree a (b - a) (by omega)
        refine ⟨hA a ha, ?_, ?_⟩
        · have : a + (b - a) = b := by omega
          rw [this]; exact hA b hb
        · have : a + 2 * (b - a) = 2 * b - a := by omega
          rw [this]; exact hA (2 * b - a) hc
    · unfold indDist
      rw [all_normSub]
  induction Q generalizing P with
  | nil => simp [prodAtom, heval]
  | cons q qs ih =>
    simp only [prodAtom, ih, List.map_cons, List.prod_cons, indDist_insertUniq]
    cases A q <;> simp <;> omega

theorem indicator_is_SAR3Feasible (N : Nat) (A : Nat → Bool)
    (hfree : ∀ a d, 0 < d → ¬ (A a = true ∧ A (a + d) = true ∧ A (a + 2 * d) = true)) :
    SAR3Feasible N 1 (indDist A) := by
  have hprod_nonneg : ∀ (L : List Nat), 0 ≤ (L.map (fun q => if A q then (0 : Int) else 1)).prod := by
    intro L; induction L with
    | nil => exact Int.le_refl 0 |> fun _ => by simp
    | cons x xs ih =>
      simp only [List.map_cons, List.prod_cons]
      cases A x <;> simp <;> omega
  have hind_nonneg : ∀ S, 0 ≤ indDist A S := by
    intro S; unfold indDist; cases S.all A <;> decide
  have hap2_helper : ∀ (a b c : Nat) (P Q : List Nat),
      a < b → b < c → b - a = c - b →
      0 ≤ 2 * prodAtom (indDist A) P Q - prodAtom (indDist A) (insertUniq a P) Q -
          prodAtom (indDist A) (insertUniq b P) Q - prodAtom (indDist A) (insertUniq c P) Q := by
    intro a b c P Q hab hbc hstep
    rw [prodAtom_indDist A hfree, prodAtom_indDist A hfree, prodAtom_indDist A hfree, prodAtom_indDist A hfree,
        indDist_insertUniq, indDist_insertUniq, indDist_insertUniq]
    have hmul_nn : 0 ≤ indDist A P * (Q.map (fun q => if A q then (0 : Int) else 1)).prod :=
      Int.mul_nonneg (hind_nonneg P) (hprod_nonneg Q)
    have hnot3 : ¬ (A a = true ∧ A b = true ∧ A c = true) := by
      intro ⟨ha, hb, hc⟩
      apply hfree a (b - a) (by omega)
      refine ⟨ha, ?_, ?_⟩
      · have : a + (b - a) = b := by omega
        rw [this]; exact hb
      · have : a + 2 * (b - a) = c := by omega
        rw [this]; exact hc
    have hsum2 : (if A a then (1 : Int) else 0) + (if A b then 1 else 0) + (if A c then 1 else 0) ≤ 2 := by
      cases ha : A a <;> cases hb : A b <;> cases hc : A c <;> simp_all
    have hfac : ∀ (k1 k2 k3 x : Int), 2 * x - k1 * x - k2 * x - k3 * x = (2 - k1 - k2 - k3) * x := by
      intro k1 k2 k3 x
      rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, hfac]
    exact Int.mul_nonneg (by omega) hmul_nn
  refine
    { posD := by decide
      norm_empty := rfl
      bounds := fun S => by unfold indDist; cases S.all A <;> decide
      zero_3ap := fun S h3 => by
        unfold indDist
        cases hall : S.all A with
        | false => rfl
        | true =>
          exfalso
          simp only [has3APSub, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h3
          rcases h3 with ⟨a, ha, b, hb, hlt, hc⟩
          have hA := List.all_eq_true.mp hall
          apply hfree a (b - a) (by omega)
          refine ⟨hA a ha, ?_, ?_⟩
          · have : a + (b - a) = b := by omega
            rw [this]; exact hA b hb
          · have : a + 2 * (b - a) = 2 * b - a := by omega
            rw [this]; exact hA (2 * b - a) hc
      atom4_nonneg := fun a b c d m _ _ _ _ _ => by
        unfold atom4Val
        dsimp only
        rw [prodAtom_indDist A hfree]
        exact Int.mul_nonneg (hind_nonneg _) (hprod_nonneg _)
      ap2_nonneg := fun a b c u v m hab hbc _ hstep _ _ _ _ _ _ _ _ _ => by
        unfold ap2Val
        dsimp only
        exact hap2_helper a b c _ _ hab hbc hstep }

/-! ## Part 2: Unconditional All-`N` Pure 4-Atom `1/2` Barrier & Strict `SA_R3` Separation -/

def symHalfDist (S : List Nat) : Int :=
  match S.length with
  | 0 => 6
  | 1 => 3
  | 2 => 1
  | _ => 0

private theorem insertUniq_length_of_not_mem {x : Nat} {L : List Nat} (hx : x ∉ L) :
    (insertUniq x L).length = L.length + 1 := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.mem_cons, not_or] at hx
    unfold insertUniq
    split
    · rfl
    · split
      · next heq => exact absurd (beq_iff_eq.mp heq) hx.1
      · simp [ih hx.2]

private theorem mem_insertUniq_iff (x y : Nat) (L : List Nat) :
    y ∈ insertUniq x L ↔ y = x ∨ y ∈ L := by
  induction L with
  | nil => simp [insertUniq]
  | cons a t ih =>
    unfold insertUniq
    split
    · simp
    · split
      · next heq =>
        have := beq_iff_eq.mp heq; subst this
        simp only [List.mem_cons]; constructor
        · rintro (rfl | ht); exact Or.inl rfl; exact Or.inr (Or.inr ht)
        · rintro (rfl | rfl | ht); exact Or.inl rfl; exact Or.inl rfl; exact Or.inr ht
      · simp only [List.mem_cons, ih]; constructor
        · rintro (rfl | rfl | ht); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr ht)
        · rintro (rfl | rfl | ht); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr ht)

private theorem normSub_length_eq_of_nodup {S : List Nat} (hnd : S.Nodup) :
    (normSub S).length = S.length := by
  have hmem : ∀ (L : List Nat) (x : Nat), x ∈ normSub L ↔ x ∈ L := by
    intro L; induction L with
    | nil => intro x; simp [normSub]
    | cons a t ih =>
      intro x; simp only [normSub, mem_insertUniq_iff, ih, List.mem_cons]
  induction S with
  | nil => rfl
  | cons a t ih =>
    simp only [List.nodup_cons] at hnd
    unfold normSub
    rw [insertUniq_length_of_not_mem (fun h => hnd.1 ((hmem t a).mp h)), ih hnd.2]
    rfl

private theorem prodAtom_symHalf (P Q : List Nat) (hndP : P.Nodup) (hndQ : Q.Nodup)
    (hdisj : ∀ q ∈ Q, q ∉ P) (hsz : P.length + Q.length ≤ 4) :
    prodAtom symHalfDist P Q =
      match P.length, Q.length with
      | 0, 0 => 6 | 0, 1 => 3 | 0, 2 => 1 | 0, 3 => 0 | 0, 4 => 0
      | 1, 0 => 3 | 1, 1 => 2 | 1, 2 => 1 | 1, 3 => 0
      | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 1
      | _, _ => 0 := by
  induction Q generalizing P with
  | nil =>
    simp only [prodAtom, List.length_nil]
    unfold evalY
    split
    · next h3 =>
      have hge3 : 3 ≤ P.length := by
        simp only [has3APSub, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h3
        rcases h3 with ⟨a, ha, b, hb, hlt, hc⟩
        cases P with
        | nil => cases ha
        | cons x1 r1 =>
          cases r1 with
          | nil => simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb; omega
          | cons x2 r2 =>
            cases r2 with
            | nil => simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc; omega
            | cons _ _ => simp
      cases hP : P.length with
      | zero => omega
      | succ n =>
        cases n with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ _ => rfl
    · rw [symHalfDist, normSub_length_eq_of_nodup hndP]
      cases hP : P.length with
      | zero => rfl
      | succ n =>
        cases n with
        | zero => rfl
        | succ m =>
          cases m with
          | zero => rfl
          | succ _ => rfl
  | cons q qs ih =>
    simp only [List.nodup_cons] at hndQ
    have hqP : q ∉ P := hdisj q (List.mem_cons_self ..)
    have hndP' : (insertUniq q P).Nodup := by
      clear ih hdisj hsz
      induction P with
      | nil => simp [insertUniq]
      | cons a t iht =>
        simp only [List.nodup_cons, List.mem_cons, not_or] at hndP hqP
        unfold insertUniq
        split
        · exact List.nodup_cons.mpr ⟨fun h => by simp only [List.mem_cons] at h; rcases h with rfl | ht; exact hqP.1 rfl; exact hqP.2 ht, List.nodup_cons.mpr hndP⟩
        · split
          · next heq => exact absurd (beq_iff_eq.mp heq) hqP.1
          · exact List.nodup_cons.mpr ⟨fun h => by rw [mem_insertUniq_iff] at h; rcases h with rfl | ht; exact hqP.1 rfl; exact hndP.1 ht, iht hndP.2 hqP.2⟩
    have hdisj1 : ∀ x ∈ qs, x ∉ P := fun x hx => hdisj x (List.mem_cons_of_mem q hx)
    have hdisj2 : ∀ x ∈ qs, x ∉ insertUniq q P := by
      intro x hx hmem
      rw [mem_insertUniq_iff] at hmem
      rcases hmem with rfl | hP'
      · exact hndQ.1 hx
      · exact hdisj x (List.mem_cons_of_mem q hx) hP'
    have hsz1 : P.length + qs.length ≤ 4 := by simp only [List.length_cons] at hsz; omega
    have hsz2 : (insertUniq q P).length + qs.length ≤ 4 := by
      rw [insertUniq_length_of_not_mem hqP]; simp only [List.length_cons] at hsz; omega
    simp only [prodAtom, ih P hndP hndQ.2 hdisj1 hsz1, ih (insertUniq q P) hndP' hndQ.2 hdisj2 hsz2,
      insertUniq_length_of_not_mem hqP, List.length_cons]
    simp only [List.length_cons] at hsz
    cases hP : P.length with
    | zero =>
      cases hQ : qs.length with
      | zero => rfl
      | succ q1 => cases q1 with | zero => rfl | succ q2 => cases q2 with | zero => rfl | succ q3 => cases q3 with | zero => rfl | succ _ => omega
    | succ n =>
      cases n with
      | zero =>
        cases hQ : qs.length with
        | zero => rfl
        | succ q1 => cases q1 with | zero => rfl | succ q2 => cases q2 with | zero => rfl | succ _ => omega
      | succ m =>
        cases m with
        | zero =>
          cases hQ : qs.length with
          | zero => rfl
          | succ q1 => cases q1 with | zero => rfl | succ _ => omega
        | succ m2 =>
          cases m2 with
          | zero => cases hQ : qs.length with | zero => rfl | succ _ => omega
          | succ _ => omega

private theorem symHalf_table_nonneg (a b : Nat) :
    0 ≤ (match a, b with
      | 0, 0 => (6 : Int) | 0, 1 => 3 | 0, 2 => 1 | 0, 3 => 0 | 0, 4 => 0
      | 1, 0 => 3 | 1, 1 => 2 | 1, 2 => 1 | 1, 3 => 0
      | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 1
      | _, _ => 0) := by
  cases a with
  | zero => cases b with | zero => decide | succ b1 => cases b1 with | zero => decide | succ b2 => cases b2 with | zero => decide | succ b3 => cases b3 with | zero => decide | succ b4 => cases b4 with | zero => decide | succ _ => exact Int.le_refl 0
  | succ a1 => cases a1 with
    | zero => cases b with | zero => decide | succ b1 => cases b1 with | zero => decide | succ b2 => cases b2 with | zero => decide | succ b3 => cases b3 with | zero => decide | succ _ => exact Int.le_refl 0
    | succ a2 => cases a2 with
      | zero => cases b with | zero => decide | succ b1 => cases b1 with | zero => decide | succ b2 => cases b2 with | zero => decide | succ _ => exact Int.le_refl 0
      | succ _ => exact Int.le_refl 0

theorem pure_atom4_barrier_half_all_N (N : Nat) :
    PureAtom4Feasible N 6 symHalfDist ∧ 2 * saObj N symHalfDist = 6 * (N : Int) := by
  refine ⟨?_, ?_⟩
  · refine
      { posD := by decide
        norm_empty := rfl
        bounds := fun S => by
          unfold symHalfDist
          cases S.length with
          | zero => exact ⟨by decide, by decide⟩
          | succ n => cases n with
            | zero => exact ⟨by decide, by decide⟩
            | succ m => cases m with
              | zero => exact ⟨by decide, by decide⟩
              | succ _ => change (0 : Int) ≤ 0 ∧ (0 : Int) ≤ 6; decide
        zero_3ap := fun S h3 => by
          have hge3 : 3 ≤ S.length := by
            simp only [has3APSub, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h3
            rcases h3 with ⟨a, ha, b, hb, hlt, hc⟩
            cases S with
            | nil => cases ha
            | cons x1 r1 =>
              cases r1 with
              | nil => simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb; omega
              | cons x2 r2 =>
                cases r2 with
                | nil => simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc; omega
                | cons _ _ => simp
          unfold symHalfDist
          cases h : S.length with
          | zero => omega
          | succ n => cases n with | zero => omega | succ m => cases m with | zero => omega | succ _ => rfl
        atom4_nonneg := fun a b c d m hab hbc hcd _ _ => by
          have hstep : ∀ (x : Nat) (b : Bool) (P Q : List Nat),
              P.Nodup → Q.Nodup → (∀ q ∈ Q, q ∉ P) → (∀ p ∈ P, p < x) → (∀ q ∈ Q, q < x) →
              let pq := if b then (insertUniq x P, Q) else (P, x :: Q)
              pq.1.Nodup ∧ pq.2.Nodup ∧ (∀ q ∈ pq.2, q ∉ pq.1) ∧
              (∀ p ∈ pq.1, p ≤ x) ∧ (∀ q ∈ pq.2, q ≤ x) ∧
              pq.1.length + pq.2.length ≤ P.length + Q.length + 1 := by
            intro x b P Q hndP hndQ hdisj hPx hQx
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨hndP, List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl x (hQx x h), hndQ⟩, ?_,
                fun p hp => Nat.le_of_lt (hPx p hp),
                fun q hq => by simp only [List.mem_cons] at hq; rcases hq with rfl | hq'; exact Nat.le_refl _; exact Nat.le_of_lt (hQx q hq'),
                by simp only [List.length_cons]; omega⟩
              intro q hq hP
              simp only [List.mem_cons] at hq
              rcases hq with rfl | hq'
              · exact Nat.lt_irrefl _ (hPx _ hP)
              · exact hdisj q hq' hP
            · simp only [↓reduceIte]
              have hxP : x ∉ P := fun h => Nat.lt_irrefl x (hPx x h)
              have hndP' : (insertUniq x P).Nodup := by
                clear hndQ hdisj hQx hPx
                induction P with
                | nil => simp [insertUniq]
                | cons u t iht =>
                  simp only [List.nodup_cons, List.mem_cons, not_or] at hndP hxP
                  unfold insertUniq; split
                  · exact List.nodup_cons.mpr ⟨fun h => by simp only [List.mem_cons] at h; rcases h with rfl | ht; exact hxP.1 rfl; exact hxP.2 ht, List.nodup_cons.mpr hndP⟩
                  · split
                    · next heq => exact absurd (beq_iff_eq.mp heq) hxP.1
                    · exact List.nodup_cons.mpr ⟨fun h => by rw [mem_insertUniq_iff] at h; rcases h with rfl | ht; exact hxP.1 rfl; exact hndP.1 ht, iht hndP.2 hxP.2⟩
              refine ⟨hndP', hndQ, ?_, ?_, fun q hq => Nat.le_of_lt (hQx q hq),
                by rw [insertUniq_length_of_not_mem hxP]; omega⟩
              · intro q hq hP; rw [mem_insertUniq_iff] at hP
                rcases hP with rfl | hP'; exact Nat.lt_irrefl q (hQx q hq); exact hdisj q hq hP'
              · intro p hp; rw [mem_insertUniq_iff] at hp
                rcases hp with rfl | hp'; exact Nat.le_refl _; exact Nat.le_of_lt (hPx p hp')
          have s1 := hstep a (m % 2 == 1) [] [] List.nodup_nil List.nodup_nil (fun _ h => absurd h (List.not_mem_nil)) (fun _ h => absurd h (List.not_mem_nil)) (fun _ h => absurd h (List.not_mem_nil))
          have s2 := hstep b ((m / 2) % 2 == 1) _ _ s1.1 s1.2.1 s1.2.2.1
            (fun p hp => Nat.lt_of_le_of_lt (s1.2.2.2.1 p hp) hab)
            (fun q hq => Nat.lt_of_le_of_lt (s1.2.2.2.2.1 q hq) hab)
          have s3 := hstep c ((m / 4) % 2 == 1) _ _ s2.1 s2.2.1 s2.2.2.1
            (fun p hp => Nat.lt_of_le_of_lt (s2.2.2.2.1 p hp) hbc)
            (fun q hq => Nat.lt_of_le_of_lt (s2.2.2.2.2.1 q hq) hbc)
          have s4 := hstep d ((m / 8) % 2 == 1) _ _ s3.1 s3.2.1 s3.2.2.1
            (fun p hp => Nat.lt_of_le_of_lt (s3.2.2.2.1 p hp) hcd)
            (fun q hq => Nat.lt_of_le_of_lt (s3.2.2.2.2.1 q hq) hcd)
          unfold atom4Val
          dsimp only
          have hrew := prodAtom_symHalf _ _ s4.1 s4.2.1 s4.2.2.1
            (by have h1 := s1.2.2.2.2.2; have h2 := s2.2.2.2.2.2; have h3 := s3.2.2.2.2.2; have h4 := s4.2.2.2.2.2; simp only [List.length_nil] at h1; omega)
          rw [hrew]
          exact symHalf_table_nonneg _ _ }
  · unfold saObj
    have hsum : ∀ n : Nat, ((List.range n).map (fun i => symHalfDist [i])).sum = 3 * (n : Int) := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, symHalfDist, List.length_cons, List.length_nil]
        omega
    rw [hsum N]; omega

theorem pure_atom4_violates_ap2 (N : Nat) (hN : 5 ≤ N) :
    ap2Val symHalfDist 0 1 2 3 4 3 = -1 ∧ ¬ SAR3Feasible N 6 symHalfDist := by
  have hval : ap2Val symHalfDist 0 1 2 3 4 3 = -1 := by decide +kernel
  refine ⟨hval, fun h => ?_⟩
  have hnn := h.ap2_nonneg 0 1 2 3 4 3 (by decide) (by decide) (by omega) rfl
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hval] at hnn; omega

/-! ## Part 3: Pure-Kernel Sparse Polynomial Dual Verifier for `SA_R3(17)` -/

inductive DualTerm where
  | atom4 (w a b c d m : Nat)
  | ap2 (w a b c u v m : Nat)

def codeOfSub : List Nat → Nat
  | [] => 0
  | [a] => a + 1
  | [a, b] => (a + 1) * 18 + (b + 1)
  | [a, b, c] => ((a + 1) * 18 + (b + 1)) * 18 + (c + 1)
  | [a, b, c, d] => (((a + 1) * 18 + (b + 1)) * 18 + (c + 1)) * 18 + (d + 1)
  | _ => 0

def subOfCode (k : Nat) : List Nat :=
  if k == 0 then []
  else if k < 18 then [k - 1]
  else if k < 18 * 18 then [k / 18 - 1, k % 18 - 1]
  else if k < 18 * 18 * 18 then [k / (18 * 18) - 1, (k / 18) % 18 - 1, k % 18 - 1]
  else [k / (18 * 18 * 18) - 1, (k / (18 * 18)) % 18 - 1, (k / 18) % 18 - 1, k % 18 - 1]

private theorem subOfCode_codeOfSub (S : List Nat) (hsz : S.length ≤ 4) (hlt : ∀ x ∈ S, x < 17) :
    subOfCode (codeOfSub S) = S := by
  match S with
  | [] => rfl
  | [a] =>
    have ha : a < 17 := hlt a (List.mem_cons_self ..)
    unfold codeOfSub subOfCode
    have h0 : (a + 1 == 0) = false := beq_false_of_ne (by omega)
    have h1 : a + 1 < 18 := by omega
    simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
    exact congrArg (fun z => [z]) (by omega)
  | [a, b] =>
    have ha : a < 17 := hlt a (List.mem_cons_self ..)
    have hb : b < 17 := hlt b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    unfold codeOfSub subOfCode
    have h1 : ((a + 1) * 18 + (b + 1) == 0) = false := beq_false_of_ne (by omega)
    have h2 : ¬ ((a + 1) * 18 + (b + 1) < 18) := by omega
    have h3 : (a + 1) * 18 + (b + 1) < 18 * 18 := by omega
    simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
    congr 1; omega; congr 1; omega
  | [a, b, c] =>
    have ha : a < 17 := hlt a (List.mem_cons_self ..)
    have hb : b < 17 := hlt b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hc : c < 17 := hlt c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    unfold codeOfSub subOfCode
    have h1 : (((a + 1) * 18 + (b + 1)) * 18 + (c + 1) == 0) = false := beq_false_of_ne (by omega)
    have h2 : ¬ (((a + 1) * 18 + (b + 1)) * 18 + (c + 1) < 18) := by omega
    have h3 : ¬ (((a + 1) * 18 + (b + 1)) * 18 + (c + 1) < 18 * 18) := by omega
    have h4 : ((a + 1) * 18 + (b + 1)) * 18 + (c + 1) < 18 * 18 * 18 := by omega
    simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]
    congr 1; omega; congr 1; omega; congr 1; omega
  | [a, b, c, d] =>
    have ha : a < 17 := hlt a (List.mem_cons_self ..)
    have hb : b < 17 := hlt b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hc : c < 17 := hlt c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hd : d < 17 := hlt d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    unfold codeOfSub subOfCode
    have h1 : ((((a + 1) * 18 + (b + 1)) * 18 + (c + 1)) * 18 + (d + 1) == 0) = false := beq_false_of_ne (by omega)
    have h2 : ¬ ((((a + 1) * 18 + (b + 1)) * 18 + (c + 1)) * 18 + (d + 1) < 18) := by omega
    have h3 : ¬ ((((a + 1) * 18 + (b + 1)) * 18 + (c + 1)) * 18 + (d + 1) < 18 * 18) := by omega
    have h4 : ¬ ((((a + 1) * 18 + (b + 1)) * 18 + (c + 1)) * 18 + (d + 1) < 18 * 18 * 18) := by omega
    simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]
    congr 1; omega; congr 1; omega; congr 1; omega; congr 1; omega
  | _ :: _ :: _ :: _ :: _ :: _ => simp at hsz

def evalSparse (y : List Nat → Int) : List (Nat × Int) → Int
  | [] => 0
  | (k, c) :: t => c * evalY y (subOfCode k) + evalSparse y t

def mergeSparseFuel : Nat → List (Nat × Int) → List (Nat × Int) → List (Nat × Int)
  | 0, L1, L2 => L1 ++ L2
  | _, [], L2 => L2
  | _, L1, [] => L1
  | fuel + 1, (k1, c1) :: t1, (k2, c2) :: t2 =>
      if k1 < k2 then (k1, c1) :: mergeSparseFuel fuel t1 ((k2, c2) :: t2)
      else if k2 < k1 then (k2, c2) :: mergeSparseFuel fuel ((k1, c1) :: t1) t2
      else
        let c := c1 + c2
        if c == 0 then mergeSparseFuel fuel t1 t2
        else (k1, c) :: mergeSparseFuel fuel t1 t2

def mergeSparse (L1 L2 : List (Nat × Int)) : List (Nat × Int) :=
  mergeSparseFuel (L1.length + L2.length) L1 L2

private theorem evalSparse_append (y : List Nat → Int) :
    ∀ L1 L2 : List (Nat × Int),
      evalSparse y (L1 ++ L2) = evalSparse y L1 + evalSparse y L2
  | [], L2 => by simp [evalSparse]
  | (k1, c1) :: t1, L2 => by simp only [List.cons_append, evalSparse, evalSparse_append y t1 L2]; omega

private theorem evalSparse_mergeFuel (y : List Nat → Int) :
    ∀ (fuel : Nat) (L1 L2 : List (Nat × Int)),
      evalSparse y (mergeSparseFuel fuel L1 L2) = evalSparse y L1 + evalSparse y L2
  | 0, L1, L2 => evalSparse_append y L1 L2
  | _ + 1, [], L2 => by simp [mergeSparseFuel, evalSparse]
  | _ + 1, (k1, c1) :: t1, [] => by simp [mergeSparseFuel, evalSparse]
  | fuel + 1, (k1, c1) :: t1, (k2, c2) :: t2 => by
    unfold mergeSparseFuel
    split
    · simp only [evalSparse, evalSparse_mergeFuel y fuel t1 ((k2, c2) :: t2)]; omega
    · split
      · simp only [evalSparse, evalSparse_mergeFuel y fuel ((k1, c1) :: t1) t2]; omega
      · next h1 h2 =>
        have hk : k1 = k2 := by omega
        subst hk
        dsimp only
        split
        · next hc0 =>
          have hsum0 : c1 + c2 = 0 := beq_iff_eq.mp hc0
          rw [evalSparse_mergeFuel y fuel t1 t2]
          simp only [evalSparse]
          have hmul0 : c1 * evalY y (subOfCode k1) + c2 * evalY y (subOfCode k1) = 0 := by
            rw [← Int.add_mul, hsum0, Int.zero_mul]
          omega
        · simp only [evalSparse, evalSparse_mergeFuel y fuel t1 t2, Int.add_mul]; omega

private theorem evalSparse_merge (y : List Nat → Int) (L1 L2 : List (Nat × Int)) :
    evalSparse y (mergeSparse L1 L2) = evalSparse y L1 + evalSparse y L2 :=
  evalSparse_mergeFuel y (L1.length + L2.length) L1 L2

def expandProd (w : Int) (P : List Nat) : List Nat → List (Nat × Int)
  | [] => if has3APSub P then [] else [(codeOfSub P, w)]
  | q :: qs => mergeSparse (expandProd w P qs) (expandProd (-w) (insertUniq q P) qs)

private theorem insertUniq_length_le (x : Nat) (L : List Nat) : (insertUniq x L).length ≤ L.length + 1 := by
  induction L with
  | nil => simp [insertUniq]
  | cons a t ih =>
    unfold insertUniq; split
    · simp
    · split
      · simp
      · simp; omega

private theorem expandProd_sound (y : List Nat → Int) (w : Int) :
    ∀ (P Q : List Nat), P.length + Q.length ≤ 4 →
      (∀ x ∈ P, x < 17) → (∀ x ∈ Q, x < 17) →
      evalSparse y (expandProd w P Q) = w * prodAtom y P Q
  | P, [], hsz, hP, _ => by
    unfold expandProd prodAtom
    split
    · next h3 => simp [evalSparse, evalY, h3]
    · simp only [evalSparse, Int.add_zero]
      rw [subOfCode_codeOfSub P (by simpa using hsz) hP]
  | P, q :: qs, hsz, hP, hQ => by
    unfold expandProd prodAtom
    rw [evalSparse_merge]
    have hq17 : q < 17 := hQ q (List.mem_cons_self ..)
    have hP'_len : (insertUniq q P).length ≤ P.length + 1 := insertUniq_length_le q P
    have hP'_lt : ∀ x ∈ insertUniq q P, x < 17 := by
      intro x hx; rw [mem_insertUniq_iff] at hx
      rcases hx with rfl | hxP; exact hq17; exact hP x hxP
    have h1 := expandProd_sound y w P qs (by simp at hsz; omega) hP (fun x hx => hQ x (List.mem_cons_of_mem q hx))
    have h2 := expandProd_sound y (-w) (insertUniq q P) qs (by simp at hsz; omega) hP'_lt (fun x hx => hQ x (List.mem_cons_of_mem q hx))
    rw [h1, h2, Int.neg_mul, Int.mul_sub]
    omega

def expandTerm : DualTerm → List (Nat × Int)
  | .atom4 w a b c d m =>
      let P0 : List Nat := []
      let (P1, Q1) := if m % 2 == 1 then (insertUniq a P0, []) else (P0, [a])
      let (P2, Q2) := if (m / 2) % 2 == 1 then (insertUniq b P1, Q1) else (P1, b :: Q1)
      let (P3, Q3) := if (m / 4) % 2 == 1 then (insertUniq c P2, Q2) else (P2, c :: Q2)
      let (P4, Q4) := if (m / 8) % 2 == 1 then (insertUniq d P3, Q3) else (P3, d :: Q3)
      expandProd (w : Int) P4 Q4
  | .ap2 w a b c u v m =>
      let (P1, Q1) := if (m / 2) % 2 == 0 then ([u], []) else ([], [u])
      let (P2, Q2) := if m % 2 == 0 then (insertUniq v P1, Q1) else (P1, v :: Q1)
      let wI : Int := (w : Int)
      mergeSparse
        (mergeSparse (expandProd (2 * wI) P2 Q2) (expandProd (-wI) (insertUniq a P2) Q2))
        (mergeSparse (expandProd (-wI) (insertUniq b P2) Q2) (expandProd (-wI) (insertUniq c P2) Q2))

def termValid17 : DualTerm → Bool
  | .atom4 _ a b c d m => a < b && b < c && c < d && d < 17 && m < 16
  | .ap2 _ a b c u v m =>
      a < b && b < c && c < 17 && (b - a == c - b) &&
      u < v && v < 17 && u != a && u != b && u != c && v != a && v != b && v != c && m < 4

private theorem expandTerm_nonneg {D : Int} {y : List Nat → Int} (hF : SAR3Feasible 17 D y)
    (t : DualTerm) (hv : termValid17 t = true) :
    0 ≤ evalSparse y (expandTerm t) := by
  cases t with
  | atom4 w a b c d m =>
    simp only [termValid17, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with ⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hd17⟩, hm16⟩
    unfold expandTerm
    dsimp only
    have ha17 : a < 17 := by omega
    have hb17 : b < 17 := by omega
    have hc17 : c < 17 := by omega
    have hstep : ∀ (x : Nat) (hx : x < 17) (b : Bool) (P Q : List Nat),
        (∀ z ∈ P, z < 17) → (∀ z ∈ Q, z < 17) →
        let pq := if b then (insertUniq x P, Q) else (P, x :: Q)
        pq.1.length + pq.2.length ≤ P.length + Q.length + 1 ∧
        (∀ z ∈ pq.1, z < 17) ∧ (∀ z ∈ pq.2, z < 17) := by
      intro x hx b P Q hP hQ
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨by simp only [List.length_cons]; omega, hP, fun z hz => by simp only [List.mem_cons] at hz; rcases hz with rfl | hz'; exact hx; exact hQ z hz'⟩
      · simp only [↓reduceIte]
        refine ⟨by have := insertUniq_length_le x P; omega, fun z hz => by rw [mem_insertUniq_iff] at hz; rcases hz with rfl | hz'; exact hx; exact hP z hz', hQ⟩
    have s1 := hstep a ha17 (m % 2 == 1) [] [] (fun _ h => absurd h (List.not_mem_nil)) (fun _ h => absurd h (List.not_mem_nil))
    have s2 := hstep b hb17 ((m / 2) % 2 == 1) _ _ s1.2.1 s1.2.2
    have s3 := hstep c hc17 ((m / 4) % 2 == 1) _ _ s2.2.1 s2.2.2
    have s4 := hstep d hd17 ((m / 8) % 2 == 1) _ _ s3.2.1 s3.2.2
    rw [expandProd_sound y (w : Int) _ _ (by have h1 := s1.1; have h2 := s2.1; have h3 := s3.1; have h4 := s4.1; simp only [List.length_nil] at h1; omega) s4.2.1 s4.2.2]
    have hnn := hF.atom4_nonneg a b c d m hab hbc hcd hd17 hm16
    unfold atom4Val at hnn
    exact Int.mul_nonneg (Int.natCast_nonneg w) hnn
  | ap2 w a b c u v m =>
    simp only [termValid17, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hv
    rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hbc⟩, hc17⟩, hstep_eq⟩, huv⟩, hv17⟩, hua⟩, hub⟩, huc⟩, hva⟩, hvb⟩, hvc⟩, hm4⟩
    have ha17 : a < 17 := by omega
    have hb17 : b < 17 := by omega
    have hu17 : u < 17 := by omega
    unfold expandTerm
    dsimp only
    rw [evalSparse_merge, evalSparse_merge, evalSparse_merge]
    have hap2_eval : ∀ (P2 Q2 : List Nat), P2.length + Q2.length ≤ 2 →
        (∀ x ∈ P2, x < 17) → (∀ x ∈ Q2, x < 17) →
        evalSparse y (expandProd (2 * (w : Int)) P2 Q2) +
          evalSparse y (expandProd (-(w : Int)) (insertUniq a P2) Q2) +
          (evalSparse y (expandProd (-(w : Int)) (insertUniq b P2) Q2) +
           evalSparse y (expandProd (-(w : Int)) (insertUniq c P2) Q2)) =
        (w : Int) * (2 * prodAtom y P2 Q2 - prodAtom y (insertUniq a P2) Q2 -
          prodAtom y (insertUniq b P2) Q2 - prodAtom y (insertUniq c P2) Q2) := by
      intro P2 Q2 hlen2 hP2_lt hQ2_lt
      have hlt_ins : ∀ z, z < 17 → ∀ x ∈ insertUniq z P2, x < 17 := by
        intro z hz x hx; rw [mem_insertUniq_iff] at hx; rcases hx with rfl | hx'; exact hz; exact hP2_lt x hx'
      rw [expandProd_sound y (2 * (w : Int)) P2 Q2 (by omega) hP2_lt hQ2_lt,
          expandProd_sound y (-(w : Int)) (insertUniq a P2) Q2 (by have := insertUniq_length_le a P2; omega) (hlt_ins a ha17) hQ2_lt,
          expandProd_sound y (-(w : Int)) (insertUniq b P2) Q2 (by have := insertUniq_length_le b P2; omega) (hlt_ins b hb17) hQ2_lt,
          expandProd_sound y (-(w : Int)) (insertUniq c P2) Q2 (by have := insertUniq_length_le c P2; omega) (hlt_ins c hc17) hQ2_lt]
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.neg_mul, Int.neg_mul, Int.neg_mul,
          ← Int.mul_assoc, Int.mul_comm 2 (w : Int), Int.mul_assoc]
      omega
    have hP1 : (if (m / 2) % 2 == 0 then ([u], []) else ([], [u])).1.length +
               (if (m / 2) % 2 == 0 then ([u], []) else ([], [u])).2.length = 1 := by
      cases ((m / 2) % 2 == 0) <;> rfl
    have hP1_lt : ∀ x ∈ (if (m / 2) % 2 == 0 then ([u], []) else ([], [u])).1, x < 17 := by
      cases ((m / 2) % 2 == 0) <;> simp [hu17]
    have hQ1_lt : ∀ x ∈ (if (m / 2) % 2 == 0 then ([u], []) else ([], [u])).2, x < 17 := by
      cases ((m / 2) % 2 == 0) <;> simp [hu17]
    have hstep2 : ∀ (b : Bool) (P Q : List Nat), P.length + Q.length = 1 →
        (∀ x ∈ P, x < 17) → (∀ x ∈ Q, x < 17) →
        let pq := if b then (insertUniq v P, Q) else (P, v :: Q)
        pq.1.length + pq.2.length ≤ 2 ∧ (∀ x ∈ pq.1, x < 17) ∧ (∀ x ∈ pq.2, x < 17) := by
      intro b P Q h1 hP hQ
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨by simp only [List.length_cons]; omega, hP, fun x hx => by simp only [List.mem_cons] at hx; rcases hx with rfl | hx'; exact hv17; exact hQ x hx'⟩
      · simp only [↓reduceIte]
        refine ⟨by have := insertUniq_length_le v P; omega, fun x hx => by rw [mem_insertUniq_iff] at hx; rcases hx with rfl | hx'; exact hv17; exact hP x hx', hQ⟩
    have s2 := hstep2 (m % 2 == 0) _ _ hP1 hP1_lt hQ1_lt
    rw [hap2_eval _ _ s2.1 s2.2.1 s2.2.2]
    have hnn := hF.ap2_nonneg a b c u v m hab hbc hc17 hstep_eq huv hv17 hua hub huc hva hvb hvc hm4
    unfold ap2Val at hnn; dsimp only at hnn
    exact Int.mul_nonneg (Int.natCast_nonneg w) hnn

def mergePairs : List (List (Nat × Int)) → List (List (Nat × Int))
  | [] => []
  | [x] => [x]
  | x :: y :: rest => mergeSparse x y :: mergePairs rest

def mergeAll : Nat → List (List (Nat × Int)) → List (Nat × Int)
  | _, [] => []
  | _, [x] => x
  | 0, x :: a :: rest => (a :: rest).foldl mergeSparse x
  | fuel + 1, a :: b :: rest => mergeAll fuel (mergePairs (a :: b :: rest))

private theorem evalSparse_mergePairs (y : List Nat → Int) :
    ∀ L : List (List (Nat × Int)),
      ((mergePairs L).map (evalSparse y)).sum = (L.map (evalSparse y)).sum
  | [] => rfl
  | [_] => rfl
  | x :: y_ :: rest => by
    simp only [mergePairs, List.map_cons, List.sum_cons, evalSparse_merge, evalSparse_mergePairs y rest]
    omega

private theorem evalSparse_mergeAll (y : List Nat → Int) :
    ∀ (fuel : Nat) (L : List (List (Nat × Int))),
      evalSparse y (mergeAll fuel L) = (L.map (evalSparse y)).sum
  | fuel, [] => by cases fuel <;> rfl
  | fuel, [x] => by cases fuel <;> simp [mergeAll]
  | 0, x :: a :: rest => by
    simp only [mergeAll, List.map_cons, List.sum_cons]
    have hfold : ∀ (R : List (List (Nat × Int))) (acc : List (Nat × Int)),
        evalSparse y (R.foldl mergeSparse acc) = evalSparse y acc + (R.map (evalSparse y)).sum := by
      intro R; induction R with
      | nil => intro acc; simp
      | cons hd t ih => intro acc; simp only [List.foldl_cons, ih, evalSparse_merge, List.map_cons, List.sum_cons]; omega
    simpa [List.map_cons, List.sum_cons] using hfold (a :: rest) x
  | fuel + 1, a :: b :: rest => by
    change evalSparse y (mergeAll fuel (mergePairs (a :: b :: rest))) = _
    rw [evalSparse_mergeAll y fuel (mergePairs (a :: b :: rest)), evalSparse_mergePairs]

def posPart : Int → Int
  | Int.ofNat n => Int.ofNat n
  | Int.negSucc _ => 0

private theorem mul_le_posPart_mul {c v D : Int} (hv0 : 0 ≤ v) (hvD : v ≤ D) :
    c * v ≤ posPart c * D := by
  cases c with
  | ofNat n =>
    simp only [posPart]
    exact Int.mul_le_mul_of_nonneg_left hvD (Int.natCast_nonneg n)
  | negSucc n =>
    simp only [posPart, Int.zero_mul]
    have hnn := Int.mul_nonneg (show 0 ≤ -Int.negSucc n by omega) hv0
    rw [Int.neg_mul] at hnn; omega

def dualUpperNum (L : List (Nat × Int)) : Int :=
  let constTerm := (L.filter (fun p => p.1 == 0) |>.map Prod.snd).sum
  let slackOther := (L.filter (fun p => p.1 != 0) |>.map (fun p =>
    if 1 ≤ p.1 && p.1 ≤ 17 then posPart (p.2 + 10000000) else posPart p.2)).sum
  let missingSingle := ((List.range 17).filter (fun i => !(L.any (fun p => p.1 == i + 1)))).length * (10000000 : Int)
  constTerm + slackOther + missingSingle

private theorem evalSparse_le_dualUpperNum {D : Int} {y : List Nat → Int} (hF : SAR3Feasible 17 D y)
    (L : List (Nat × Int)) :
    evalSparse y L + 10000000 * saObj 17 y ≤ dualUpperNum L * D := by
  have hDnn : 0 ≤ D := Int.le_of_lt hF.posD
  have hevalY_b : ∀ k, 0 ≤ evalY y (subOfCode k) ∧ evalY y (subOfCode k) ≤ D := by
    intro k; unfold evalY; split
    · exact ⟨Int.le_refl 0, hDnn⟩
    · exact hF.bounds _
  have hevalY_0 : evalY y (subOfCode 0) = D := by
    change evalY y [] = D
    unfold evalY
    have hno3 : has3APSub [] = false := rfl
    rw [hno3]; exact hF.norm_empty
  have hevalY_single : ∀ i, i < 17 → evalY y (subOfCode (i + 1)) = y [i] := by
    intro i hi
    have hsub : subOfCode (i + 1) = [i] := by
      unfold subOfCode
      have h0 : (i + 1 == 0) = false := beq_false_of_ne (by omega)
      have h1 : i + 1 < 18 := by omega
      simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
      exact congrArg (fun z => [z]) (by omega)
    rw [hsub]; unfold evalY
    have hno3 : has3APSub [i] = false := by
      simp only [has3APSub, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_false_iff]
      left; exact decide_eq_false (Nat.lt_irrefl i)
    simp [hno3, normSub, insertUniq]
  have hterm : ∀ (M : List (Nat × Int)),
      evalSparse y M + 10000000 * ((M.filter (fun p => 1 ≤ p.1 && p.1 ≤ 17)).map (fun p => evalY y (subOfCode p.1))).sum ≤
      ((M.filter (fun p => p.1 == 0) |>.map Prod.snd).sum +
       (M.filter (fun p => p.1 != 0) |>.map (fun p =>
         if 1 ≤ p.1 && p.1 ≤ 17 then posPart (p.2 + 10000000) else posPart p.2)).sum) * D := by
    intro M; induction M with
    | nil => simp [evalSparse]
    | cons p t ih =>
      rcases p with ⟨k, c⟩
      simp only [evalSparse, List.filter_cons]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [beq_self_eq_true, bne_self_eq_false, ↓reduceIte, Bool.false_eq_true,
          show (1 ≤ (0 : Nat) && (0 : Nat) ≤ 17) = false by decide, List.map_cons, List.sum_cons, hevalY_0]
        rw [Int.add_mul] at ih ⊢
        rw [Int.add_mul]; omega
      · have hbeq0 : (k == 0) = false := beq_false_of_ne hk0
        have hbne0 : (k != 0) = true := bne_iff_ne.mpr hk0
        by_cases h1 : 1 ≤ k ∧ k ≤ 17
        · have hb1 : (1 ≤ k && k ≤ 17) = true := Bool.and_eq_true_iff.mpr ⟨decide_eq_true h1.1, decide_eq_true h1.2⟩
          simp only [hbeq0, hbne0, hb1, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
          have ⟨hlo, hhi⟩ := hevalY_b k
          have hstep : (c + 10000000) * evalY y (subOfCode k) ≤ posPart (c + 10000000) * D :=
            mul_le_posPart_mul hlo hhi
          have hadd : c * evalY y (subOfCode k) + 10000000 * evalY y (subOfCode k) =
              (c + 10000000) * evalY y (subOfCode k) := (Int.add_mul c 10000000 _).symm
          rw [Int.mul_add]
          rw [Int.add_mul] at ih ⊢
          rw [Int.add_mul]; omega
        · have hb1 : (1 ≤ k && k ≤ 17) = false := by
            cases hb : (1 ≤ k && k ≤ 17)
            · rfl
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb; exact absurd hb h1
          simp only [hbeq0, hbne0, hb1, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
          have ⟨hlo, hhi⟩ := hevalY_b k
          have hstep : c * evalY y (subOfCode k) ≤ posPart c * D :=
            mul_le_posPart_mul hlo hhi
          rw [Int.add_mul] at ih ⊢
          rw [Int.add_mul]; omega
  have h1 := hterm L
  have hobj_split : saObj 17 y ≤
      ((L.filter (fun p => 1 ≤ p.1 && p.1 ≤ 17)).map (fun p => evalY y (subOfCode p.1))).sum +
      (((List.range 17).filter (fun i => !(L.any (fun p => p.1 == i + 1)))).length : Int) * D := by
    have hper : ∀ (R : List Nat), R.Nodup → (∀ i ∈ R, i < 17) →
        (R.map (fun i => y [i])).sum ≤
        ((L.filter (fun p => 1 ≤ p.1 && p.1 ≤ 17 && R.contains (p.1 - 1))).map (fun p => evalY y (subOfCode p.1))).sum +
        ((R.filter (fun i => !(L.any (fun p => p.1 == i + 1)))).length : Int) * D := by
      intro R; induction R with
      | nil =>
        intro _ _; simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil, Int.ofNat_zero, Int.zero_mul, Int.add_zero]
        have hnil : L.filter (fun p => 1 ≤ p.1 && p.1 ≤ 17 && ([] : List Nat).contains (p.1 - 1)) = [] := by
          rw [List.filter_eq_nil_iff]; intro p _; simp
        rw [hnil]; exact Int.le_refl 0
      | cons i rs ihr =>
        intro hndR hltR
        simp only [List.nodup_cons] at hndR
        have hi17 : i < 17 := hltR i (List.mem_cons_self ..)
        have ih_rs := ihr hndR.2 (fun x hx => hltR x (List.mem_cons_of_mem i hx))
        have hpart : ∀ (M : List (Nat × Int)),
            ((M.filter (fun p => 1 ≤ p.1 && p.1 ≤ 17 && (i :: rs).contains (p.1 - 1))).map (fun p => evalY y (subOfCode p.1))).sum =
            ((M.filter (fun p => p.1 == i + 1)).map (fun p => evalY y (subOfCode p.1))).sum +
            ((M.filter (fun p => 1 ≤ p.1 && p.1 ≤ 17 && rs.contains (p.1 - 1))).map (fun p => evalY y (subOfCode p.1))).sum := by
          intro M; induction M with
          | nil => rfl
          | cons q qs ihq =>
            rcases q with ⟨k, c⟩
            by_cases hki : k = i + 1
            · subst hki
              have hnotrs : rs.contains i = false := by
                cases hc : rs.contains i
                · rfl
                · exact absurd (List.contains_iff_mem.mp hc) hndR.1
              have hcond1 : (1 ≤ i + 1 && i + 1 ≤ 17 && (i :: rs).contains (i + 1 - 1)) = true := by
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, Nat.add_sub_cancel]
                exact ⟨⟨by omega, by omega⟩, List.mem_cons_self ..⟩
              have hcond2 : (1 ≤ i + 1 && i + 1 ≤ 17 && rs.contains (i + 1 - 1)) = false := by
                simp only [Nat.add_sub_cancel, hnotrs, Bool.and_false]
              simp only [List.filter_cons, hcond1, hcond2, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ihq]
              omega
            · have hbf : (k == i + 1) = false := beq_false_of_ne hki
              have hsame : (1 ≤ k && k ≤ 17 && (i :: rs).contains (k - 1)) =
                  (1 ≤ k && k ≤ 17 && rs.contains (k - 1)) := by
                by_cases h1 : 1 ≤ k ∧ k ≤ 17
                · have hne_i : k - 1 ≠ i := by omega
                  have hci : (i :: rs).contains (k - 1) = rs.contains (k - 1) := by
                    apply Bool.eq_iff_iff.mpr
                    simp only [List.contains_iff_mem, List.mem_cons]
                    exact ⟨fun h => h.resolve_left hne_i, Or.inr⟩
                  rw [hci]
                · have hb : (1 ≤ k && k ≤ 17) = false := by
                    cases hc : (1 ≤ k && k ≤ 17); rfl
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact absurd hc h1
                  simp [hb]
              simp only [List.filter_cons, hbf, hsame, Bool.false_eq_true, ↓reduceIte]
              cases hc : (1 ≤ k && k ≤ 17 && rs.contains (k - 1))
              · simp only [Bool.false_eq_true, ↓reduceIte]; exact ihq
              · simp only [↓reduceIte, List.map_cons, List.sum_cons, ihq]; omega
        rw [hpart L]
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        cases hany : L.any (fun p => p.1 == i + 1) with
        | false =>
          have hyD : y [i] ≤ D := (hF.bounds [i]).2
          have h0 : 0 ≤ ((L.filter (fun p => p.1 == i + 1)).map (fun p => evalY y (subOfCode p.1))).sum := by
            have hnil : L.filter (fun p => p.1 == i + 1) = [] := by
              rw [List.filter_eq_nil_iff]; intro p hp
              cases hpeq : (p.1 == i + 1)
              · intro h; cases h
              · have := (List.any_eq_true (p := fun q : Nat × Int => q.1 == i + 1)).mpr ⟨p, hp, hpeq⟩
                rw [hany] at this; exact absurd this (by decide)
            rw [hnil]; exact Int.le_refl 0
          simp only [Bool.not_false, ↓reduceIte, List.length_cons, Int.natCast_add, Int.ofNat_one, Int.add_mul, Int.one_mul]
          omega
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hge : y [i] ≤ ((L.filter (fun p => p.1 == i + 1)).map (fun p => evalY y (subOfCode p.1))).sum := by
            rcases List.any_eq_true.mp hany with ⟨p0, hp0, hp0_eq⟩
            have hmem : p0 ∈ L.filter (fun p => p.1 == i + 1) := List.mem_filter.mpr ⟨hp0, hp0_eq⟩
            have hval0 : evalY y (subOfCode p0.1) = y [i] := by
              rw [beq_iff_eq.mp hp0_eq]; exact hevalY_single i hi17
            have hsum_ge : ∀ (F : List (Nat × Int)), (∀ q ∈ F, 0 ≤ evalY y (subOfCode q.1)) →
                p0 ∈ F → evalY y (subOfCode p0.1) ≤ (F.map (fun q => evalY y (subOfCode q.1))).sum := by
              intro F; induction F with
              | nil => intro _ hm; cases hm
              | cons q qs ihF =>
                intro hnn hm
                simp only [List.map_cons, List.sum_cons]
                simp only [List.mem_cons] at hm
                rcases hm with rfl | hqs
                · have hrest : 0 ≤ (qs.map (fun r => evalY y (subOfCode r.1))).sum := by
                    clear ihF hval0 hmem hp0 hp0_eq hany
                    induction qs with
                    | nil => exact Int.le_refl 0
                    | cons r rs ihrs =>
                      simp only [List.map_cons, List.sum_cons]
                      have h1_ := hnn r (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                      have h2_ := ihrs (fun u hu => by
                        simp only [List.mem_cons] at hu
                        rcases hu with rfl | hu'
                        · exact hnn u (List.mem_cons_self ..)
                        · exact hnn u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu')))
                      omega
                  omega
                · have hqnn := hnn q (List.mem_cons_self ..)
                  have hrest := ihF (fun u hu => hnn u (List.mem_cons_of_mem _ hu)) hqs
                  omega
            rw [← hval0]
            exact hsum_ge _ (fun q _ => (hevalY_b q.1).1) hmem
          omega
    have h17 := hper (List.range 17) List.nodup_range (fun i hi => List.mem_range.mp hi)
    have hfilt : L.filter (fun p => 1 ≤ p.1 && p.1 ≤ 17 && (List.range 17).contains (p.1 - 1)) =
        L.filter (fun p => 1 ≤ p.1 && p.1 ≤ 17) := by
      congr 1; funext p
      by_cases h1 : 1 ≤ p.1 ∧ p.1 ≤ 17
      · have hm : (List.range 17).contains (p.1 - 1) = true :=
          List.contains_iff_mem.mpr (List.mem_range.mpr (by omega))
        rw [hm, Bool.and_true]
      · have hb : (1 ≤ p.1 && p.1 ≤ 17) = false := by
          cases hc : (1 ≤ p.1 && p.1 ≤ 17); rfl
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact absurd hc h1
        rw [hb]; rfl
    rw [hfilt] at h17
    exact h17
  have h10m : 10000000 * saObj 17 y ≤
      10000000 * ((L.filter (fun p => 1 ≤ p.1 && p.1 ≤ 17)).map (fun p => evalY y (subOfCode p.1))).sum +
      (((List.range 17).filter (fun i => !(L.any (fun p => p.1 == i + 1)))).length * (10000000 : Int)) * D := by
    have := Int.mul_le_mul_of_nonneg_left hobj_split (by decide : (0 : Int) ≤ 10000000)
    rw [Int.mul_add] at this
    have hassoc : (10000000 : Int) * ((((List.range 17).filter (fun i => !(L.any (fun p => p.1 == i + 1)))).length : Int) * D) =
        (((List.range 17).filter (fun i => !(L.any (fun p => p.1 == i + 1)))).length * (10000000 : Int)) * D := by
      rw [← Int.mul_assoc, Int.mul_comm (10000000 : Int)]
    omega
  unfold dualUpperNum
  rw [Int.add_mul]
  omega

/-! ## Part 4: Exact 490-Term Integer Dual Certificate for `SA_R3(17)` -/

def saR3Cert17Part0 : List DualTerm :=
[
  .atom4 1278663 0 1 2 3 2,
  .atom4 857350 0 1 2 3 4,
  .atom4 2029301 0 1 2 4 1,
  .atom4 310950 0 1 2 4 4,
  .atom4 375158 0 1 2 10 9,
  .atom4 1021375 0 1 3 4 0,
  .atom4 834895 0 1 3 4 13,
  .atom4 186480 0 1 3 4 14,
  .atom4 39443 0 1 3 6 3,
  .atom4 946479 0 1 3 6 8,
  .atom4 370677 0 1 4 7 5,
  .atom4 485017 0 1 4 7 8,
  .atom4 375158 0 1 5 10 8,
  .atom4 179502 0 1 8 15 4,
  .atom4 1387373 0 2 3 4 8,
  .atom4 866754 0 2 3 6 8,
  .atom4 487845 0 2 4 6 2,
  .atom4 1875037 0 2 4 6 4,
  .atom4 715627 0 2 4 8 4,
  .atom4 172605 0 2 5 8 4,
  .atom4 14535 0 2 5 10 3,
  .atom4 389693 0 2 6 10 8,
  .atom4 589107 0 2 6 12 8,
  .atom4 257000 0 2 8 16 8,
  .atom4 257000 0 2 9 16 3,
  .atom4 906865 0 3 4 5 0,
  .atom4 1856236 0 3 5 6 1,
  .atom4 92020 0 3 5 6 6,
  .atom4 148437 0 3 5 9 12,
  .atom4 148437 0 3 5 9 14,
  .atom4 217845 0 3 6 7 1,
  .atom4 1350060 0 3 6 8 2,
  .atom4 544849 0 3 6 9 2,
  .atom4 148437 0 3 6 10 2,
  .atom4 530096 0 3 6 12 1,
  .atom4 608424 0 3 6 12 4,
  .atom4 608424 0 3 6 12 10,
  .atom4 148437 0 3 9 10 9,
  .atom4 148437 0 3 9 10 14,
  .atom4 544849 0 3 9 15 5,
  .atom4 285505 0 4 5 6 0,
  .atom4 557742 0 4 5 10 1,
  .atom4 634628 0 4 5 10 4,
  .atom4 1354599 0 4 6 8 8,
  .atom4 139282 0 4 7 14 1,
  .atom4 376842 0 4 7 14 4,
  .atom4 255044 0 4 8 16 1,
  .atom4 1305958 0 4 8 16 4,
  .atom4 45578 0 4 9 14 3,
  .atom4 21645 0 4 10 16 3,
  .atom4 386992 0 4 10 16 4,
  .atom4 216131 0 5 6 12 6,
  .atom4 148437 0 5 9 10 1,
  .atom4 365347 0 5 10 15 2,
  .atom4 365347 0 5 10 15 4,
  .atom4 365347 0 5 10 15 9,
  .atom4 465438 0 6 7 12 2,
  .atom4 465438 0 6 7 12 12,
  .atom4 44251 0 6 7 14 4,
  .atom4 544849 0 6 9 12 8,
  .atom4 342742 0 6 12 14 4,
  .atom4 389693 0 6 12 16 2
]

def saR3Cert17Part1 : List DualTerm :=
[
  .atom4 239359 0 6 12 16 12,
  .atom4 93835 0 7 8 9 8,
  .atom4 73503 0 7 8 14 2,
  .atom4 155997 0 7 8 14 8,
  .atom4 73503 0 7 8 16 6,
  .atom4 93835 0 7 9 14 6,
  .atom4 465438 0 7 12 14 1,
  .atom4 78091 0 7 12 14 8,
  .atom4 258681 0 7 14 16 12,
  .atom4 93835 0 8 9 16 6,
  .atom4 297163 0 8 12 14 0,
  .atom4 297163 0 8 12 14 14,
  .atom4 1416604 0 8 12 16 2,
  .atom4 239359 0 8 12 16 8,
  .atom4 258681 0 8 14 16 1,
  .atom4 544849 0 9 12 15 5,
  .atom4 544849 0 9 12 15 8,
  .atom4 1216459 1 2 3 4 4,
  .atom4 372738 1 2 3 5 4,
  .atom4 139967 1 2 3 12 10,
  .atom4 279086 1 2 4 6 8,
  .atom4 730326 1 2 4 7 4,
  .atom4 465828 1 2 4 7 8,
  .atom4 593818 1 2 5 8 8,
  .atom4 39580 1 2 5 9 4,
  .atom4 279086 1 2 6 11 3,
  .atom4 279086 1 2 6 11 8,
  .atom4 787548 1 3 5 7 2,
  .atom4 1260279 1 3 5 7 4,
  .atom4 2116778 1 3 5 9 1,
  .atom4 489568 1 3 6 9 9,
  .atom4 178732 1 3 6 11 1,
  .atom4 170056 1 3 7 13 8,
  .atom4 1589939 1 3 8 15 4,
  .atom4 1097229 1 3 8 15 6,
  .atom4 265911 1 3 9 15 3,
  .atom4 228411 1 3 9 15 5,
  .atom4 444615 1 3 9 15 8,
  .atom4 1041276 1 4 5 7 2,
  .atom4 621230 1 4 6 7 1,
  .atom4 518753 1 4 6 7 6,
  .atom4 876069 1 4 7 8 2,
  .atom4 306234 1 4 7 13 1,
  .atom4 306234 1 4 7 13 4,
  .atom4 306234 1 4 7 13 10,
  .atom4 547605 1 4 7 16 1,
  .atom4 547605 1 4 7 16 10,
  .atom4 165208 1 4 8 15 4,
  .atom4 790471 1 5 7 9 8,
  .atom4 375158 1 5 7 10 0,
  .atom4 375158 1 5 7 10 14,
  .atom4 260583 1 5 7 13 6,
  .atom4 260583 1 5 7 13 8,
  .atom4 166617 1 5 8 11 8,
  .atom4 315067 1 5 8 15 4,
  .atom4 35753 1 5 9 13 2,
  .atom4 316333 1 5 9 13 4,
  .atom4 136213 1 6 7 13 6,
  .atom4 489568 1 6 9 11 1,
  .atom4 383733 1 6 11 16 2,
  .atom4 383733 1 6 11 16 4,
  .atom4 383733 1 6 11 16 9
]

def saR3Cert17Part2 : List DualTerm :=
[
  .atom4 624537 1 7 8 15 4,
  .atom4 375158 1 7 10 13 2,
  .atom4 158709 1 7 11 13 1,
  .atom4 421253 1 7 13 15 1,
  .atom4 120350 1 7 13 15 10,
  .atom4 251197 1 7 13 15 12,
  .atom4 547605 1 7 13 16 10,
  .atom4 685551 1 8 9 15 2,
  .atom4 337494 1 8 11 15 2,
  .atom4 139967 1 8 12 15 2,
  .atom4 534110 1 8 13 15 2,
  .atom4 163872 1 8 15 16 2,
  .atom4 154493 2 3 4 12 9,
  .atom4 143005 2 3 5 6 0,
  .atom4 143005 2 3 5 6 14,
  .atom4 492710 2 3 5 8 8,
  .atom4 216131 2 3 7 12 8,
  .atom4 301075 2 4 5 6 8,
  .atom4 104357 2 4 5 8 4,
  .atom4 64777 2 4 5 10 0,
  .atom4 64777 2 4 5 10 14,
  .atom4 385301 2 4 6 10 1,
  .atom4 365822 2 4 6 10 4,
  .atom4 34801 2 4 6 12 12,
  .atom4 144269 2 4 7 12 6,
  .atom4 296980 2 4 7 12 8,
  .atom4 10610 2 4 7 14 0,
  .atom4 10610 2 4 7 14 11,
  .atom4 165208 2 4 8 14 4,
  .atom4 234896 2 4 8 16 0,
  .atom4 234896 2 4 8 16 7,
  .atom4 190645 2 4 9 14 4,
  .atom4 636434 2 4 9 14 8,
  .atom4 73946 2 4 9 16 1,
  .atom4 442177 2 4 9 16 8,
  .atom4 270202 2 4 10 14 0,
  .atom4 270202 2 4 10 14 7,
  .atom4 314104 2 4 10 16 2,
  .atom4 39580 2 5 7 8 1,
  .atom4 36009 2 5 8 9 1,
  .atom4 131821 2 5 8 9 4,
  .atom4 140366 2 5 8 10 1,
  .atom4 148081 2 5 8 11 2,
  .atom4 148081 2 5 8 11 9,
  .atom4 69756 2 5 8 14 1,
  .atom4 276009 2 5 8 14 4,
  .atom4 69756 2 5 8 14 10,
  .atom4 75589 2 5 9 10 0,
  .atom4 75589 2 5 9 10 14,
  .atom4 247846 2 6 10 14 2,
  .atom4 270202 2 6 10 14 4,
  .atom4 279086 2 6 11 12 0,
  .atom4 279086 2 6 11 12 14,
  .atom4 247846 2 6 12 14 0,
  .atom4 247846 2 6 12 14 14,
  .atom4 390366 2 7 8 12 2,
  .atom4 621684 2 7 8 14 10,
  .atom4 73503 2 7 9 12 2,
  .atom4 73503 2 7 9 16 6,
  .atom4 306461 2 7 11 12 1,
  .atom4 306461 2 7 11 12 6,
  .atom4 557674 2 7 12 14 1
]

def saR3Cert17Part3 : List DualTerm :=
[
  .atom4 74620 2 7 12 14 2,
  .atom4 79208 2 7 12 16 12,
  .atom4 518665 2 8 9 14 5,
  .atom4 93835 2 8 9 16 4,
  .atom4 279086 2 8 11 14 2,
  .atom4 131006 2 8 11 14 5,
  .atom4 131006 2 8 11 14 8,
  .atom4 139967 2 8 12 14 2,
  .atom4 118262 2 8 14 16 1,
  .atom4 75589 2 9 10 16 2,
  .atom4 64973 2 9 12 14 0,
  .atom4 64973 2 9 12 14 13,
  .atom4 374801 2 9 12 16 2,
  .atom4 168728 2 9 12 16 8,
  .atom4 118262 2 9 14 16 5,
  .atom4 1593896 3 4 5 6 2,
  .atom4 744107 3 4 5 6 4,
  .atom4 530350 3 4 5 7 1,
  .atom4 429127 3 4 5 8 2,
  .atom4 316755 3 4 5 9 2,
  .atom4 225760 3 4 5 12 10,
  .atom4 78619 3 4 6 7 0,
  .atom4 78619 3 4 6 7 7,
  .atom4 118757 3 4 6 8 8,
  .atom4 178732 3 4 7 11 1,
  .atom4 326164 3 4 8 12 8,
  .atom4 547884 3 4 8 13 6,
  .atom4 178732 3 4 8 13 8,
  .atom4 1203830 3 5 6 7 8,
  .atom4 495418 3 5 7 9 4,
  .atom4 187717 3 5 7 11 1,
  .atom4 121565 3 5 7 11 4,
  .atom4 216131 3 5 7 12 12,
  .atom4 137628 3 5 8 13 4,
  .atom4 183624 3 5 9 15 8,
  .atom4 816730 3 6 8 9 6,
  .atom4 364900 3 6 9 15 4,
  .atom4 826370 3 7 8 13 4,
  .atom4 826370 3 7 8 13 6,
  .atom4 344335 3 7 11 15 2,
  .atom4 81392 3 7 11 15 4,
  .atom4 177105 3 8 11 13 2,
  .atom4 169987 3 8 12 13 1,
  .atom4 496151 3 8 12 13 6,
  .atom4 29683 3 8 13 15 10,
  .atom4 148437 3 9 10 15 6,
  .atom4 279337 3 9 11 15 1,
  .atom4 279337 3 9 11 15 6,
  .atom4 260515 3 9 12 15 2,
  .atom4 260515 3 9 12 15 5,
  .atom4 260515 3 9 12 15 8,
  .atom4 178704 3 9 13 15 1,
  .atom4 41 3 9 13 15 6,
  .atom4 1696521 4 5 6 7 4,
  .atom4 316755 4 5 9 14 6,
  .atom4 316755 4 5 9 14 8,
  .atom4 225760 4 5 10 12 8,
  .atom4 276009 4 5 10 14 0,
  .atom4 276009 4 5 10 14 7,
  .atom4 165208 4 6 7 8 8,
  .atom4 485637 4 6 8 10 4,
  .atom4 233398 4 6 10 16 1
]

def saR3Cert17Part4 : List DualTerm :=
[
  .atom4 237671 4 6 11 12 1,
  .atom4 231015 4 6 11 13 7,
  .atom4 219014 4 7 9 14 4,
  .atom4 547605 4 7 10 16 1,
  .atom4 310523 4 8 9 14 4,
  .atom4 148991 4 8 10 16 4,
  .atom4 369152 4 8 12 13 1,
  .atom4 231015 4 9 10 11 8,
  .atom4 442177 4 9 10 16 3,
  .atom4 442177 4 9 10 16 4,
  .atom4 231015 4 9 11 13 3,
  .atom4 429799 4 9 12 14 1,
  .atom4 165208 4 9 12 15 3,
  .atom4 65807 4 9 13 14 1,
  .atom4 231015 4 10 11 16 6,
  .atom4 225024 4 10 12 16 1,
  .atom4 549677 4 10 13 16 2,
  .atom4 549677 4 10 13 16 5,
  .atom4 511171 4 10 13 16 8,
  .atom4 586956 4 10 14 16 1,
  .atom4 237671 4 11 12 13 5,
  .atom4 104313 4 12 13 14 9,
  .atom4 172605 5 6 7 8 2,
  .atom4 113349 5 6 7 8 4,
  .atom4 45052 5 6 7 11 1,
  .atom4 216131 5 6 7 12 1,
  .atom4 94224 5 7 8 9 2,
  .atom4 325911 5 7 8 9 4,
  .atom4 508612 5 7 10 15 8,
  .atom4 206253 5 8 11 14 4,
  .atom4 206253 5 8 11 14 9,
  .atom4 142665 5 8 11 15 1,
  .atom4 187717 5 9 11 13 2,
  .atom4 166617 5 9 11 13 8,
  .atom4 169987 5 9 12 13 8,
  .atom4 169987 5 10 13 15 8,
  .atom4 276009 5 10 14 15 1,
  .atom4 276009 5 10 14 15 12,
  .atom4 816730 6 7 8 9 4,
  .atom4 44251 6 7 11 14 0,
  .atom4 44251 6 7 11 14 7,
  .atom4 136213 6 7 11 16 8,
  .atom4 136213 6 7 13 16 7,
  .atom4 136213 6 7 13 16 9,
  .atom4 650065 6 8 10 12 2,
  .atom4 117515 6 8 11 14 8,
  .atom4 364900 6 9 11 15 0,
  .atom4 364900 6 9 11 15 7,
  .atom4 339082 6 10 12 14 2,
  .atom4 380587 6 10 12 14 8,
  .atom4 136213 6 10 13 16 4,
  .atom4 386992 6 10 14 16 1,
  .atom4 73264 6 11 12 14 0,
  .atom4 73264 6 11 12 14 7,
  .atom4 650065 6 11 12 16 2,
  .atom4 488336 6 11 12 16 8,
  .atom4 22092 6 11 14 16 12,
  .atom4 364900 6 11 15 16 1,
  .atom4 364900 6 14 15 16 9,
  .atom4 781636 7 8 9 10 2,
  .atom4 370608 7 8 9 11 2,
  .atom4 30955 7 8 9 11 4
]

def saR3Cert17Part5 : List DualTerm :=
[
  .atom4 73503 7 8 9 16 1,
  .atom4 781636 7 8 10 13 6,
  .atom4 133502 7 8 11 14 2,
  .atom4 476517 7 9 11 13 2,
  .atom4 724817 7 9 11 15 1,
  .atom4 508612 7 10 13 15 9,
  .atom4 547605 7 10 13 16 4,
  .atom4 306461 7 11 12 13 4,
  .atom4 2063279 7 11 13 15 8,
  .atom4 136213 7 11 13 16 3,
  .atom4 136213 7 11 13 16 7,
  .atom4 44251 7 11 14 15 2,
  .atom4 190803 8 9 10 11 2,
  .atom4 177422 8 9 10 11 4,
  .atom4 139967 8 9 10 12 1,
  .atom4 44251 8 9 11 14 8,
  .atom4 908877 8 9 12 15 4,
  .atom4 164586 8 10 11 16 0,
  .atom4 164586 8 10 11 16 7,
  .atom4 21300 8 10 12 13 1,
  .atom4 1315046 8 10 12 16 1,
  .atom4 1282311 8 10 13 16 4,
  .atom4 474851 8 11 12 13 4,
  .atom4 117515 8 11 12 14 2,
  .atom4 504427 8 11 13 14 1,
  .atom4 534276 8 11 14 15 1,
  .atom4 342009 8 11 14 16 2,
  .atom4 722688 8 12 14 16 2,
  .atom4 1639228 9 10 11 12 2,
  .atom4 1245739 9 10 11 13 1,
  .atom4 70193 9 10 12 13 0,
  .atom4 22072 9 10 12 13 7,
  .atom4 48121 9 10 12 13 14,
  .atom4 500716 9 10 12 15 6,
  .atom4 595609 9 10 12 15 8,
  .atom4 245864 9 10 13 16 8,
  .atom4 548706 9 11 12 13 8,
  .atom4 1048844 9 11 12 15 4,
  .atom4 1329788 9 11 13 15 2,
  .atom4 695778 9 11 13 15 4,
  .atom4 501927 9 12 14 15 1,
  .atom4 737069 9 12 14 15 2,
  .atom4 447172 9 12 15 16 1,
  .atom4 342202 9 12 15 16 10,
  .atom4 665250 10 11 12 13 2,
  .atom4 1639510 10 11 12 13 4,
  .atom4 319917 10 11 12 14 1,
  .atom4 182254 10 11 12 16 0,
  .atom4 143276 10 11 13 16 6,
  .atom4 1877306 10 11 13 16 8,
  .atom4 276009 10 12 14 15 1,
  .atom4 1768677 10 12 14 16 2,
  .atom4 620527 10 12 14 16 4,
  .atom4 678924 10 13 14 16 1,
  .atom4 1005559 10 13 15 16 1,
  .atom4 78056 10 13 15 16 12,
  .atom4 956147 11 12 13 16 0,
  .atom4 476866 11 13 14 15 2,
  .atom4 1243277 12 13 14 15 2,
  .atom4 1422035 12 13 14 16 1,
  .atom4 1032473 12 13 15 16 0,
  .atom4 220024 12 13 15 16 7
]

def saR3Cert17Part6 : List DualTerm :=
[
  .atom4 812450 12 13 15 16 11,
  .atom4 311775 12 14 15 16 2,
  .atom4 1909450 12 14 15 16 8,
  .atom4 777884 13 14 15 16 2,
  .atom4 1416320 13 14 15 16 4,
  .ap2 492710 0 1 2 3 8 3,
  .ap2 139967 0 1 2 8 12 3,
  .ap2 78329 0 2 4 3 12 2,
  .ap2 381564 0 3 6 1 4 3,
  .ap2 485017 0 3 6 1 7 3,
  .ap2 158070 0 3 6 2 5 3,
  .ap2 630464 0 3 6 4 7 3,
  .ap2 172605 0 3 6 5 8 3,
  .ap2 450784 0 6 12 4 10 3,
  .ap2 233398 0 6 12 4 16 3,
  .ap2 117515 0 6 12 8 14 3,
  .ap2 386992 0 6 12 10 16 3,
  .ap2 45578 0 7 14 4 9 2,
  .ap2 390366 0 7 14 8 12 3,
  .ap2 179502 0 7 14 8 15 3,
  .ap2 257000 0 8 16 2 9 2,
  .ap2 258681 0 8 16 7 14 1,
  .ap2 76182 1 2 3 0 4 3,
  .ap2 217845 1 4 7 0 3 3,
  .ap2 727533 1 4 7 0 6 3,
  .ap2 39580 1 4 7 2 5 3,
  .ap2 429946 1 4 7 2 8 3,
  .ap2 167341 1 4 7 2 12 2,
  .ap2 1125211 1 4 7 3 6 3,
  .ap2 316755 1 4 7 3 9 3,
  .ap2 533484 1 4 7 5 8 3,
  .ap2 27374 1 6 11 2 12 3,
  .ap2 178663 1 7 13 3 9 3,
  .ap2 178704 1 7 13 3 15 3,
  .ap2 166617 1 7 13 5 11 3,
  .ap2 504110 1 7 13 8 11 3,
  .ap2 216205 1 7 13 9 15 3,
  .ap2 177105 1 8 15 3 11 3,
  .ap2 137628 1 8 15 5 13 3,
  .ap2 857350 2 5 8 0 3 3,
  .ap2 1354599 2 5 8 0 6 3,
  .ap2 1041276 2 5 8 1 4 3,
  .ap2 465828 2 5 8 1 7 3,
  .ap2 652086 2 5 8 3 6 3,
  .ap2 1041276 2 5 8 4 7 3,
  .ap2 634628 2 5 8 4 10 3,
  .ap2 378602 2 6 10 0 4 3,
  .ap2 89520 2 6 10 12 16 3,
  .ap2 264592 2 7 12 4 9 3,
  .ap2 366232 2 7 12 4 14 3,
  .ap2 125179 2 7 12 9 14 3,
  .ap2 589107 2 8 14 0 12 3,
  .ap2 595331 2 8 14 4 16 3,
  .ap2 163872 2 9 16 1 8 3,
  .ap2 310523 2 9 16 4 8 3,
  .ap2 79208 2 9 16 7 12 1,
  .ap2 148437 3 4 5 6 10 3,
  .ap2 169987 3 4 5 12 13 0,
  .ap2 45052 3 6 9 5 11 3,
  .ap2 489568 3 7 11 1 9 3,
  .ap2 468685 3 7 11 4 6 3,
  .ap2 279403 3 7 11 8 15 3
]

def saR3Cert17Part7 : List DualTerm :=
[
  .ap2 146276 3 8 13 1 9 3,
  .ap2 165631 3 8 13 7 15 3,
  .ap2 300904 3 9 15 1 7 3,
  .ap2 170056 3 9 15 1 13 3,
  .ap2 457732 3 9 15 5 8 3,
  .ap2 142665 3 9 15 5 11 3,
  .ap2 170056 3 9 15 7 13 3,
  .ap2 71662 4 5 6 2 3 3,
  .ap2 179502 4 6 8 0 1 3,
  .ap2 309828 4 9 14 2 12 3,
  .ap2 152711 4 9 14 7 12 3,
  .ap2 389693 4 10 16 0 6 3,
  .ap2 140366 4 10 16 2 8 3,
  .ap2 202870 4 10 16 6 12 3,
  .ap2 32359 5 7 9 13 15 3,
  .ap2 158709 5 8 11 1 7 3,
  .ap2 158709 5 8 11 1 13 3,
  .ap2 183624 5 8 11 3 15 3,
  .ap2 183624 5 8 11 9 15 3,
  .ap2 375402 5 9 13 1 8 3,
  .ap2 508612 5 9 13 7 15 3,
  .ap2 441892 5 9 13 10 12 3,
  .ap2 40746 5 10 15 4 14 3,
  .ap2 93704 6 10 14 0 4 3,
  .ap2 346280 6 10 14 12 16 3,
  .ap2 1627 7 9 11 1 3 3,
  .ap2 163872 8 10 12 15 16 3,
  .ap2 650065 8 11 14 6 12 3,
  .ap2 1048844 8 11 14 9 12 3,
  .ap2 501927 8 11 14 9 15 3,
  .ap2 521975 8 11 14 10 13 3,
  .ap2 1299451 8 11 14 10 16 3,
  .ap2 1048844 8 11 14 12 15 3,
  .ap2 777884 8 11 14 13 16 3,
  .ap2 40746 9 12 15 4 14 1,
  .ap2 306461 9 12 15 7 13 3,
  .ap2 592366 9 12 15 8 11 3,
  .ap2 354774 9 12 15 8 14 3,
  .ap2 1175546 9 12 15 10 13 3,
  .ap2 763631 9 12 15 10 16 3,
  .ap2 44251 9 12 15 11 14 3,
  .ap2 245864 9 12 15 13 16 3,
  .ap2 156949 10 11 12 13 14 3,
  .ap2 8375 10 12 14 4 16 1,
  .ap2 177422 10 13 16 8 11 3,
  .ap2 648499 10 13 16 9 12 3,
  .ap2 447172 10 13 16 9 15 3,
  .ap2 319917 10 13 16 11 14 3,
  .ap2 370902 10 13 16 12 15 3,
  .ap2 178732 11 12 13 3 4 0,
  .ap2 136213 11 12 13 6 10 3,
  .ap2 38506 12 14 16 4 13 1,
  .ap2 59926 12 14 16 13 15 3,
  .ap2 165208 13 14 15 4 9 1,
  .ap2 165208 14 15 16 4 8 3,
  .ap2 504427 14 15 16 8 13 3
]

def saR3Cert17All : List DualTerm :=
  saR3Cert17Part0 ++ saR3Cert17Part1 ++ saR3Cert17Part2 ++ saR3Cert17Part3 ++
  saR3Cert17Part4 ++ saR3Cert17Part5 ++ saR3Cert17Part6 ++ saR3Cert17Part7

def saR3Cert17Merged : List (Nat × Int) :=
  mergeAll 10 (saR3Cert17All.map expandTerm)

private theorem saR3Cert17_valid : saR3Cert17All.all termValid17 = true := by
  decide +kernel

private theorem saR3Cert17_bound_ok : dualUpperNum saR3Cert17Merged = 82801192 := by
  decide +kernel

theorem sa_r3_N17_strict_beat_sa_r2 {D : Int} {y : List Nat → Int} (hF : SAR3Feasible 17 D y) :
    1250000 * saObj 17 y ≤ 10350149 * D := by
  have hsum_nn : 0 ≤ ((saR3Cert17All.map expandTerm).map (evalSparse y)).sum := by
    have hall : ∀ (ts : List DualTerm), ts.all termValid17 = true →
        0 ≤ ((ts.map expandTerm).map (evalSparse y)).sum := by
      intro ts; induction ts with
      | nil => intro _; exact Int.le_refl 0
      | cons t rest ih =>
        intro h
        simp only [List.all_cons, Bool.and_eq_true] at h
        simp only [List.map_cons, List.sum_cons]
        have h1 := expandTerm_nonneg hF t h.1
        have h2 := ih h.2
        omega
    exact hall saR3Cert17All saR3Cert17_valid
  have hmerged_nn : 0 ≤ evalSparse y saR3Cert17Merged := by
    unfold saR3Cert17Merged
    rw [evalSparse_mergeAll]
    exact hsum_nn
  have hle := evalSparse_le_dualUpperNum hF saR3Cert17Merged
  rw [saR3Cert17_bound_ok] at hle
  omega

/-! ## Part 5: Unconditional All-`N` Interval Subadditivity (`limsup SA_R3(N)/N ≤ 0.48706584 < 1/2`) -/

def shiftDist (off : Nat) (y : List Nat → Int) (S : List Nat) : Int :=
  y (S.map (· + off))

private theorem has3APSub_map_add (off : Nat) (S : List Nat) :
    has3APSub (S.map (· + off)) = has3APSub S := by
  apply Bool.eq_iff_iff.mpr
  simp only [has3APSub, List.any_eq_true, List.mem_map, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hlt, c, hc, heq⟩
    refine ⟨a, ha, b, hb, by omega, ?_⟩
    have : 2 * b - a = c := by omega
    rw [this]; exact hc
  · rintro ⟨a, ha, b, hb, hlt, hc⟩
    refine ⟨a + off, ⟨a, ha, rfl⟩, b + off, ⟨b, hb, rfl⟩, by omega, 2 * b - a, hc, by omega⟩

private theorem insertUniq_map_add (off x : Nat) (L : List Nat) :
    (insertUniq x L).map (· + off) = insertUniq (x + off) (L.map (· + off)) := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    unfold insertUniq
    by_cases hlt : x < a
    · have hlt' : x + off < a + off := by omega
      simp [hlt, hlt']
    · by_cases heq : x = a
      · subst heq
        simp [hlt]
      · have hlt' : ¬ (x + off < a + off) := by omega
        have hbf1 : (x == a) = false := beq_false_of_ne heq
        have hbf2 : (x + off == a + off) = false := beq_false_of_ne (by omega)
        simp [hlt, hlt', hbf1, hbf2, ih]

private theorem normSub_map_add (off : Nat) (S : List Nat) :
    (normSub S).map (· + off) = normSub (S.map (· + off)) := by
  induction S with
  | nil => rfl
  | cons a t ih => simp only [normSub, List.map_cons, insertUniq_map_add, ih]

private theorem prodAtom_shiftDist (off : Nat) (y : List Nat → Int) (P Q : List Nat) :
    prodAtom (shiftDist off y) P Q = prodAtom y (P.map (· + off)) (Q.map (· + off)) := by
  induction Q generalizing P with
  | nil =>
    simp only [prodAtom, List.map_nil]
    unfold evalY shiftDist
    rw [has3APSub_map_add, normSub_map_add]
  | cons q qs ih =>
    simp only [prodAtom, List.map_cons, ih, insertUniq_map_add]

private theorem shiftDist_feasible {N M off : Nat} {D : Int} {y : List Nat → Int}
    (hoff : off + M ≤ N) (hF : SAR3Feasible N D y) :
    SAR3Feasible M D (shiftDist off y) := by
  refine
    { posD := hF.posD
      norm_empty := hF.norm_empty
      bounds := fun S => hF.bounds _
      zero_3ap := fun S h3 => hF.zero_3ap _ (by rw [has3APSub_map_add]; exact h3)
      atom4_nonneg := fun a b c d m hab hbc hcd hdM hm => by
        have h1 := hF.atom4_nonneg (a + off) (b + off) (c + off) (d + off) m
          (by omega) (by omega) (by omega) (by omega) hm
        unfold atom4Val at h1 ⊢
        dsimp only at h1 ⊢
        rw [prodAtom_shiftDist]
        have h16 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨
                   m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 := by omega
        rcases h16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simpa [insertUniq_map_add] using h1
      ap2_nonneg := fun a b c u v m hab hbc hcM hstep huv hvM hua hub huc hva hvb hvc hm => by
        have h1 := hF.ap2_nonneg (a + off) (b + off) (c + off) (u + off) (v + off) m
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hm
        unfold ap2Val at h1 ⊢
        dsimp only at h1 ⊢
        rw [prodAtom_shiftDist, prodAtom_shiftDist, prodAtom_shiftDist, prodAtom_shiftDist]
        have h4 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
        rcases h4 with rfl | rfl | rfl | rfl <;>
          simpa [insertUniq_map_add] using h1 }

theorem sa_r3_all_N_asymptotic_subadditivity :
    ∀ (N : Nat) {D : Int} {y : List Nat → Int}, SAR3Feasible N D y →
      1250000 * saObj N y ≤ (10350149 * ((N / 17 : Nat) : Int) + 1250000 * ((N % 17 : Nat) : Int)) * D := by
  intro N
  have hgen : ∀ (q N : Nat), N / 17 = q → ∀ {D : Int} {y : List Nat → Int}, SAR3Feasible N D y →
      1250000 * saObj N y ≤ (10350149 * (q : Int) + 1250000 * ((N % 17 : Nat) : Int)) * D := by
    intro q; induction q with
    | zero =>
      intro N hq D y hF
      have hlt17 : N < 17 := by omega
      have hmod : N % 17 = N := Nat.mod_eq_of_lt hlt17
      rw [hmod]
      have hle : saObj N y ≤ (N : Int) * D := by
        unfold saObj
        have haux : ∀ k, ((List.range k).map (fun i => y [i])).sum ≤ (k : Int) * D := by
          intro k; induction k with
          | zero => simp
          | succ k ihk =>
            rw [List.range_succ, List.map_append, List.sum_append]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, Int.natCast_add, Int.ofNat_one, Int.add_mul, Int.one_mul]
            have := (hF.bounds [k]).2; omega
        exact haux N
      have := Int.mul_le_mul_of_nonneg_left hle (by decide : (0 : Int) ≤ 1250000)
      rw [← Int.mul_assoc] at this
      simpa using this
    | succ q ihq =>
      intro N hq D y hF
      have hge17 : 17 ≤ N := by omega
      have hsub_q : (N - 17) / 17 = q := by omega
      have hsub_m : (N - 17) % 17 = N % 17 := by omega
      have hsplit : saObj N y = saObj (N - 17) y + saObj 17 (shiftDist (N - 17) y) := by
        unfold saObj shiftDist
        have hrange : ∀ (a b : Nat),
            ((List.range (a + b)).map (fun i => y [i])).sum =
            ((List.range a).map (fun i => y [i])).sum + ((List.range b).map (fun i => y [i + a])).sum := by
          intro a b; induction b with
          | zero => simp
          | succ b ihb =>
            rw [← Nat.add_assoc, List.range_succ, List.map_append, List.sum_append, ihb,
                List.range_succ, List.map_append, List.sum_append]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, Nat.add_comm b a]
            omega
        have hN : (N - 17) + 17 = N := by omega
        have := hrange (N - 17) 17
        rw [hN] at this
        simpa [List.map_cons, List.map_nil] using this
      have hF_pre : SAR3Feasible (N - 17) D y := by
        have := shiftDist_feasible (off := 0) (M := N - 17) (by omega) hF
        have hzero : shiftDist 0 y = y := by funext S; unfold shiftDist; simp
        rwa [hzero] at this
      have hF_blk : SAR3Feasible 17 D (shiftDist (N - 17) y) :=
        shiftDist_feasible (off := N - 17) (M := 17) (by omega) hF
      have h1 := ihq (N - 17) hsub_q hF_pre
      have h2 := sa_r3_N17_strict_beat_sa_r2 hF_blk
      rw [hsplit, Int.mul_add]
      rw [hsub_m] at h1
      simp only [Int.natCast_add, Int.ofNat_one, Int.mul_add, Int.add_mul, Int.mul_one] at h1 h2 ⊢
      omega
  exact fun {_ _} hF => hgen (N / 17) N rfl hF

end LinearFrontier.P6SheraliAdamsR3
