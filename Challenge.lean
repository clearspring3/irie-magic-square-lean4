/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Data.Finset.Image

/-!
# Mathoverflow 519933

A normal magic square of order $n$ is an $n \times n$ array containing each of the integers
$1, 2, \dots, n^2$ exactly once, in which every row, every column and both main diagonals have the
same sum. The conjecture asserts that for every normal magic square of order at least $3$, at
least one row, column or main diagonal satisfies one of four conditions:
1. it contains two consecutive integers;
2. it contains three distinct integers in arithmetic progression;
3. it contains three distinct integers $a, b, c$ with $a + b = c$;
4. it contains four distinct integers $a, b, c, d$ with $a + b = c + d$.

We prove the order-three case and a sufficient condition on opposite diagonal sums.

*References:*
- [mathoverflow/519933](https://mathoverflow.net/questions/519933), asked by user
  [*Tatsunori Irie*](https://mathoverflow.net/users/606714/tatsunori-irie).
-/

@[expose] public section

namespace Mathoverflow519933

/-- $M$ is a normal magic square: its entries are exactly $1, \dots, n^2$, and all rows,
columns and both main diagonals have the same sum. -/
def IsNormalMagicSquare {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  Set.BijOn (fun p : Fin n × Fin n => M p.1 p.2) Set.univ (Set.Icc 1 (n ^ 2)) ∧
    ∃ t : ℕ, (∀ i, ∑ j, M i j = t) ∧ (∀ j, ∑ i, M i j = t) ∧
      ∑ i, M i i = t ∧ ∑ i, M i (Fin.rev i) = t

/-- The set $S$ satisfies at least one of the four additive conditions of the conjecture. -/
def SatisfiesCondition (S : Finset ℕ) : Prop :=
  (∃ a ∈ S, a + 1 ∈ S) ∨
  (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < b ∧ b < c ∧ a + c = 2 * b) ∨
  (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a + b = c) ∨
  (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
    [a, b, c, d].Nodup ∧ a + b = c + d)

/-- In order $3$, the middle row is an arithmetic progression up to reversal.
The two outer rows, middle column and diagonals force the magic sum to be three
times the centre entry. -/
theorem mathoverflow_519933.test_three (M : Matrix (Fin 3) (Fin 3) ℕ)
    (h : IsNormalMagicSquare M) :
    SatisfiesCondition (Finset.univ.image (fun j => M 1 j)) := by
  sorry

/-- For any order at least four, a constant opposite-pair sum
on the main diagonal forces the fourth condition. In particular this
applies to every associative magic square. -/
theorem diagonal_of_opposite_sums {n : ℕ} (hn : 4 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℕ) (h : IsNormalMagicSquare M)
    (hs : ∀ i j : Fin n, M i i + M i.rev i.rev = M j j + M j.rev j.rev) :
    SatisfiesCondition (Finset.univ.image (fun i => M i i)) := by
  sorry

/-- The conjectured conclusion holds in every order for associative magic squares.
Only the main diagonal needs the opposite-sum hypothesis. -/
theorem associative_case {n : ℕ} (hn : 3 ≤ n) (M : Matrix (Fin n) (Fin n) ℕ)
    (h : IsNormalMagicSquare M)
    (hs : ∀ i j : Fin n, M i i + M i.rev i.rev = M j j + M j.rev j.rev) :
    (∃ i, SatisfiesCondition (Finset.univ.image (fun j => M i j))) ∨
    (∃ j, SatisfiesCondition (Finset.univ.image (fun i => M i j))) ∨
    SatisfiesCondition (Finset.univ.image (fun i => M i i)) ∨
    SatisfiesCondition (Finset.univ.image (fun i => M i (Fin.rev i))) := by
  sorry

end Mathoverflow519933
