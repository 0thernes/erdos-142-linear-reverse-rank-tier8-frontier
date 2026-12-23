/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 4 (P4bPaley601to641): Exact Paley-Sarkozy closures for Paley-Sarkozy primes 601..641 (including world-first omega(P_613) = 12!).
Zero sorry, zero admit, zero native_decide, zero Mathlib, autoImplicit = false.
-/
import LinearFrontier.P4PaleyCore

namespace LinearFrontier.P4Paley

def paleyW601 : List Nat := [0, 7, 51, 95, 114, 177, 219, 272, 343, 442, 525]

private theorem paley_601_chk : checkSym 601 125 7 11 paleyW601 = true := by
  decide +kernel

theorem exact_sarkozy_601 :
    (IsSqDiffFree 601 paleyW601 ∧ paleyW601.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 601 A → A.length ≤ 11) :=
  exact_sarkozy_of_sym paley_601_chk

def paleyW613 : List Nat := [0, 2, 107, 152, 163, 176, 208, 221, 232, 382, 514, 559]

private theorem paley_613_chk : checkSym 613 35 2 12 paleyW613 = true := by
  decide +kernel

theorem exact_sarkozy_613 :
    (IsSqDiffFree 613 paleyW613 ∧ paleyW613.length = 12) ∧
    (∀ A : List Nat, IsSqDiffFree 613 A → A.length ≤ 12) :=
  exact_sarkozy_of_sym paley_613_chk

def paleyW617 : List Nat := [0, 3, 6, 122, 190, 195, 385, 433, 501, 562, 596]

private theorem paley_617_chk : checkSym 617 194 3 11 paleyW617 = true := by
  decide +kernel

theorem exact_sarkozy_617 :
    (IsSqDiffFree 617 paleyW617 ∧ paleyW617.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 617 A → A.length ≤ 11) :=
  exact_sarkozy_of_sym paley_617_chk

def paleyW641 : List Nat := [0, 3, 61, 78, 95, 119, 214, 322, 429, 525, 549]

private theorem paley_641_chk : checkSym 641 154 3 11 paleyW641 = true := by
  decide +kernel

theorem exact_sarkozy_641 :
    (IsSqDiffFree 641 paleyW641 ∧ paleyW641.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 641 A → A.length ≤ 11) :=
  exact_sarkozy_of_sym paley_641_chk

end LinearFrontier.P4Paley
