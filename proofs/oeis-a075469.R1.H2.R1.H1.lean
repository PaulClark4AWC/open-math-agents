import OMAReductions.R_oeis_a075469_R1_H2_R1

/-!
# oeis-a075469.R1.H2.R1.H1: bilinear Fourier inversion on ZMod N

Expanding the unnormalized transform, the square of the transform at frequency a is a double
sum. Summing over a, the character sum over a of stdAddChar (-(a * (x + y))) equals N when
x + y = 0 and 0 otherwise, because the standard additive character is primitive. Taking real
parts gives the identity.
-/

open Finset

namespace A075469Fourier

theorem sum_char (N : ℕ) [NeZero N] (z : ZMod N) :
    ∑ a : ZMod N, ZMod.stdAddChar (-(a * z)) = if z = 0 then (N : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (-z) (ZMod.isPrimitive_stdAddChar N)
  simp only [neg_eq_zero, ZMod.card] at h
  have e : ∑ a : ZMod N, ZMod.stdAddChar (-(a * z)) = ∑ x, ZMod.stdAddChar (x * -z) :=
    Finset.sum_congr rfl fun a _ => by rw [mul_neg, mul_comm]
  rw [e, h]
  split_ifs <;> simp

theorem bilinear (N : ℕ) [NeZero N] (f : ZMod N → ℝ) :
    ∑ a : ZMod N, ((ZMod.dft (fun x => (f x : ℂ)) a) ^ 2).re =
      (N : ℝ) * ∑ x : ZMod N, f x * f (-x) := by
  have key : ∑ a : ZMod N, (ZMod.dft (fun x => (f x : ℂ)) a) ^ 2 =
      (N : ℂ) * ∑ x : ZMod N, ((f x * f (-x) : ℝ) : ℂ) := by
    have expand : ∀ a : ZMod N, (ZMod.dft (fun x => (f x : ℂ)) a) ^ 2 =
        ∑ x : ZMod N, ∑ y : ZMod N,
          ZMod.stdAddChar (-(a * (x + y))) * ((f x : ℂ) * (f y : ℂ)) := by
      intro a
      rw [ZMod.dft_apply, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [smul_eq_mul]
      rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul]
      congr 2
      ring
    simp_rw [expand]
    rw [Finset.sum_comm]
    have step : ∀ x : ZMod N, ∑ a : ZMod N, ∑ y : ZMod N,
        ZMod.stdAddChar (-(a * (x + y))) * ((f x : ℂ) * (f y : ℂ)) =
        (N : ℂ) * ((f x * f (-x) : ℝ) : ℂ) := by
      intro x
      rw [Finset.sum_comm]
      have inner : ∀ y : ZMod N, ∑ a : ZMod N,
          ZMod.stdAddChar (-(a * (x + y))) * ((f x : ℂ) * (f y : ℂ)) =
          (if x + y = 0 then (N : ℂ) else 0) * ((f x : ℂ) * (f y : ℂ)) := by
        intro y
        rw [← Finset.sum_mul, sum_char]
      simp_rw [inner]
      rw [Finset.sum_eq_single (-x)]
      · simp
      · intro y _ hy
        have : x + y ≠ 0 := fun h => hy (by linear_combination h)
        simp [this]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp_rw [step]
    rw [Finset.mul_sum]
  have hre := congrArg Complex.re key
  rw [Complex.re_sum] at hre
  rw [hre]
  have : (N : ℂ) * ∑ x : ZMod N, ((f x * f (-x) : ℝ) : ℂ) =
      (((N : ℝ) * ∑ x : ZMod N, f x * f (-x) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [this, Complex.ofReal_re]

end A075469Fourier

theorem OMA.solution : OMA.R_oeis_a075469_R1_H2_R1.H1 := by
  intro N _ f
  exact A075469Fourier.bilinear N f
