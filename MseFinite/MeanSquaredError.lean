/-
Copyright (c) 2026 Mateo Lafalce. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mateo Lafalce
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite mean squared error identity

On a nonempty finite set, the average minimizes the sum of squares.
-/

@[expose] public noncomputable section

open Finset

variable {ι : Type*}

/-- Average of `x` over the finite set `s`. -/
noncomputable def mean (s : Finset ι) (x : ι → ℝ) : ℝ :=
  (∑ i ∈ s, x i) / (s.card : ℝ)

variable {s : Finset ι} {x : ι → ℝ}

lemma card_mul_mean (hs : s.Nonempty) :
    (s.card : ℝ) * mean s x = ∑ i ∈ s, x i := by
  have hcard : (s.card : ℝ) ≠ 0 := by
    -- `s.card` is a positive natural; its image in `ℝ` is nonzero.
    exact Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne'
  rw [mean]
  field_simp [hcard]

lemma sum_sub_mean_eq_zero (hs : s.Nonempty) :
    ∑ i ∈ s, (x i - mean s x) = 0 := by
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_mul_mean hs, sub_self]

lemma sum_sq_sub_eq (hs : s.Nonempty) (a : ℝ) :
    ∑ i ∈ s, (x i - a) ^ 2 =
      ∑ i ∈ s, (x i - mean s x) ^ 2 + (s.card : ℝ) * (mean s x - a) ^ 2 := by
  have hdecomp (i : ι) :
      x i - a = (x i - mean s x) + (mean s x - a) := by
    ring
  have hsq (i : ι) :
      (x i - a) ^ 2 =
        (x i - mean s x) ^ 2 +
          2 * ((x i - mean s x) * (mean s x - a)) +
          (mean s x - a) ^ 2 := by
    rw [hdecomp i]
    ring
  have hcross :
      ∑ i ∈ s, 2 * ((x i - mean s x) * (mean s x - a)) = 0 := by
    calc
      ∑ i ∈ s, 2 * ((x i - mean s x) * (mean s x - a))
          = ∑ i ∈ s, (2 * (mean s x - a)) * (x i - mean s x) := by
            congr 1
            ext i
            ring
      _ = (2 * (mean s x - a)) * ∑ i ∈ s, (x i - mean s x) := by
            rw [← mul_sum]
      _ = (2 * (mean s x - a)) * 0 := by
            rw [sum_sub_mean_eq_zero hs]
      _ = 0 := by
            ring
  have hconst :
      ∑ i ∈ s, (mean s x - a) ^ 2 = (s.card : ℝ) * (mean s x - a) ^ 2 := by
    rw [sum_const, nsmul_eq_mul]
  calc
    ∑ i ∈ s, (x i - a) ^ 2
        = ∑ i ∈ s,
            ((x i - mean s x) ^ 2 +
              2 * ((x i - mean s x) * (mean s x - a)) +
              (mean s x - a) ^ 2) := by
          congr 1
          ext i
          exact hsq i
    _ = ∑ i ∈ s, (x i - mean s x) ^ 2 +
          ∑ i ∈ s, 2 * ((x i - mean s x) * (mean s x - a)) +
          ∑ i ∈ s, (mean s x - a) ^ 2 := by
          rw [sum_add_distrib, sum_add_distrib]
    _ = ∑ i ∈ s, (x i - mean s x) ^ 2 + 0 +
          (s.card : ℝ) * (mean s x - a) ^ 2 := by
          rw [hcross, hconst]
    _ = ∑ i ∈ s, (x i - mean s x) ^ 2 +
          (s.card : ℝ) * (mean s x - a) ^ 2 := by
          ring

lemma sum_sq_sub_mean_le (hs : s.Nonempty) (a : ℝ) :
    ∑ i ∈ s, (x i - mean s x) ^ 2 ≤ ∑ i ∈ s, (x i - a) ^ 2 := by
  rw [sum_sq_sub_eq hs a]
  refine le_add_of_nonneg_right ?_
  positivity
