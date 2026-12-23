/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 4 (P4cPaley653to677): Exact Paley-Sarkozy closures for Paley-Sarkozy primes 653..677.
Zero sorry, zero admit, zero native_decide, zero Mathlib, autoImplicit = false.
-/
import LinearFrontier.P4PaleyCore

namespace LinearFrontier.P4Paley

def paleyW653 : List Nat := [0, 2, 20, 22, 303, 323, 392, 429, 431, 547, 618]

private theorem paley_653_chk : checkSym 653 149 2 11 paleyW653 = true := by
  decide +kernel

theorem exact_sarkozy_653 :
    (IsSqDiffFree 653 paleyW653 ∧ paleyW653.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 653 A → A.length ≤ 11) :=
  exact_sarkozy_of_sym paley_653_chk

def paleyW661 : List Nat := [0, 2, 10, 223, 260, 317, 325, 569, 577, 631, 653]

private theorem paley_661_chk : checkSym 661 106 2 11 paleyW661 = true := by
  decide +kernel

theorem exact_sarkozy_661 :
    (IsSqDiffFree 661 paleyW661 ∧ paleyW661.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 661 A → A.length ≤ 11) :=
  exact_sarkozy_of_sym paley_661_chk

def paleyW673 : List Nat := [0, 5, 10, 15, 130, 145, 279, 413, 543, 553, 558]

private theorem paley_673_chk : checkSym 673 58 5 11 paleyW673 = true := by
  decide +kernel

theorem exact_sarkozy_673 :
    (IsSqDiffFree 673 paleyW673 ∧ paleyW673.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 673 A → A.length ≤ 11) :=
  exact_sarkozy_of_sym paley_673_chk

def paleyW677 : List Nat := [0, 2, 19, 170, 231, 233, 261, 491, 502, 521, 565]

private theorem paley_677_chk : checkSym 677 26 2 11 paleyW677 = true := by
  decide +kernel

theorem exact_sarkozy_677 :
    (IsSqDiffFree 677 paleyW677 ∧ paleyW677.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 677 A → A.length ≤ 11) :=
  exact_sarkozy_of_sym paley_677_chk

end LinearFrontier.P4Paley
