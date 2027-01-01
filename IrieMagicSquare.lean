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
  obtain ⟨hbij, t, hr, hc, hd, ha⟩ := h
  simp only [Fin.sum_univ_three] at hr hc hd ha
  change M 0 2 + M 1 1 + M 2 0 = t at ha
  have hsum : M 1 0 + M 1 2 = 2 * M 1 1 := by
    have := hr 0
    have := hr 1
    have := hr 2
    have := hc 1
    omega
  have hne : M 1 0 ≠ M 1 2 := fun e =>
    absurd (hbij.injOn (x₁ := (1, 0)) (x₂ := (1, 2)) (by simp) (by simp) e) (by decide)
  have mem (j : Fin 3) : M 1 j ∈ Finset.univ.image (fun k => M 1 k) :=
    Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  right
  left
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨_, mem 0, _, mem 1, _, mem 2, by omega, by omega, hsum⟩
  · exact ⟨_, mem 2, _, mem 1, _, mem 0, by omega, by omega, by omega⟩

/-- For any order at least four, a constant opposite-pair sum
on the main diagonal forces the fourth condition. In particular this
applies to every associative magic square. -/
theorem diagonal_of_opposite_sums {n : ℕ} (hn : 4 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℕ) (h : IsNormalMagicSquare M)
    (hs : ∀ i j : Fin n, M i i + M i.rev i.rev = M j j + M j.rev j.rev) :
    SatisfiesCondition (Finset.univ.image (fun i => M i i)) := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have inj : Function.Injective (fun i => M i i) := by
    intro i j e
    exact congrArg Prod.fst (h.1.injOn (x₁ := (i, i)) (x₂ := (j, j)) (by simp) (by simp) e)
  have mem (i : Fin n) : M i i ∈ Finset.univ.image (fun j => M j j) :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have distinct : [a, a.rev, b, b.rev].Nodup := by
    simp [Fin.ext_iff, Fin.rev, a, b]
    omega
  exact Or.inr (Or.inr (Or.inr ⟨_, mem a, _, mem a.rev, _, mem b, _, mem b.rev,
    distinct.map inj, hs a b⟩))

/-- The conjectured conclusion holds in every order for associative magic squares.
Only the main diagonal needs the opposite-sum hypothesis. -/
theorem associative_case {n : ℕ} (hn : 3 ≤ n) (M : Matrix (Fin n) (Fin n) ℕ)
    (h : IsNormalMagicSquare M)
    (hs : ∀ i j : Fin n, M i i + M i.rev i.rev = M j j + M j.rev j.rev) :
    (∃ i, SatisfiesCondition (Finset.univ.image (fun j => M i j))) ∨
    (∃ j, SatisfiesCondition (Finset.univ.image (fun i => M i j))) ∨
    SatisfiesCondition (Finset.univ.image (fun i => M i i)) ∨
    SatisfiesCondition (Finset.univ.image (fun i => M i (Fin.rev i))) := by
  rcases eq_or_lt_of_le hn with he | hlt
  · subst n
    exact Or.inl ⟨1, mathoverflow_519933.test_three M h⟩
  · exact Or.inr (Or.inr (Or.inl (diagonal_of_opposite_sums hlt M h hs)))

end Mathoverflow519933
