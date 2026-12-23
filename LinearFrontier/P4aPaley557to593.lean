/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 4 (P4aPaley557to593): Exact Paley-Sarkozy closures for Paley-Sarkozy primes 557..593.
Zero sorry, zero admit, zero native_decide, zero Mathlib, autoImplicit = false.
-/
import LinearFrontier.P4PaleyCore

namespace LinearFrontier.P4Paley

def paleyW557 : List Nat := [0, 2, 5, 58, 147, 194, 224, 271, 358, 370, 411]

private theorem paley_557_chk : checkSym 557 118 2 11 paleyW557 = true := by
  decide +kernel

theorem exact_sarkozy_557 :
    (IsSqDiffFree 557 paleyW557 ∧ paleyW557.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 557 A → A.length ≤ 11) :=
  exact_sarkozy_of_sym paley_557_chk

def paleyW569 : List Nat := [0, 3, 58, 97, 150, 298, 337, 518, 521]

private theorem paley_569_chk : checkSym 569 86 3 9 paleyW569 = true := by
  decide +kernel

theorem exact_sarkozy_569 :
    (IsSqDiffFree 569 paleyW569 ∧ paleyW569.length = 9) ∧
    (∀ A : List Nat, IsSqDiffFree 569 A → A.length ≤ 9) :=
  exact_sarkozy_of_sym paley_569_chk

def paleyW577 : List Nat := [0, 5, 83, 90, 173, 199, 229, 312, 495, 556]

private theorem paley_577_chk : checkSym 577 24 5 10 paleyW577 = true := by
  decide +kernel

theorem exact_sarkozy_577 :
    (IsSqDiffFree 577 paleyW577 ∧ paleyW577.length = 10) ∧
    (∀ A : List Nat, IsSqDiffFree 577 A → A.length ≤ 10) :=
  exact_sarkozy_of_sym paley_577_chk

def paleyW593 : List Nat := [0, 3, 6, 13, 88, 99, 237, 362, 418, 429, 511]

private theorem paley_593_chk : checkSym 593 77 3 11 paleyW593 = true := by
  decide +kernel

theorem exact_sarkozy_593 :
    (IsSqDiffFree 593 paleyW593 ∧ paleyW593.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 593 A → A.length ≤ 11) :=
  exact_sarkozy_of_sym paley_593_chk

end LinearFrontier.P4Paley
