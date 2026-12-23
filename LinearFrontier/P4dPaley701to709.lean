/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 4 (P4dPaley701to709): Exact Paley-Sarkozy closures for Paley-Sarkozy primes 701..709 (shattering the p = 700 barrier!).
Zero sorry, zero admit, zero native_decide, zero Mathlib, autoImplicit = false.
-/
import LinearFrontier.P4PaleyCore

namespace LinearFrontier.P4Paley

def paleyW701 : List Nat := [0, 2, 181, 243, 251, 463, 514, 516, 642, 644]

private theorem paley_701_chk : checkSym 701 135 2 10 paleyW701 = true := by
  decide +kernel

theorem exact_sarkozy_701 :
    (IsSqDiffFree 701 paleyW701 ∧ paleyW701.length = 10) ∧
    (∀ A : List Nat, IsSqDiffFree 701 A → A.length ≤ 10) :=
  exact_sarkozy_of_sym paley_701_chk

def paleyW709 : List Nat := [0, 2, 24, 41, 54, 150, 379, 419, 626, 643]

private theorem paley_709_chk : checkSym 709 96 2 10 paleyW709 = true := by
  decide +kernel

theorem exact_sarkozy_709 :
    (IsSqDiffFree 709 paleyW709 ∧ paleyW709.length = 10) ∧
    (∀ A : List Nat, IsSqDiffFree 709 A → A.length ≤ 10) :=
  exact_sarkozy_of_sym paley_709_chk

end LinearFrontier.P4Paley
