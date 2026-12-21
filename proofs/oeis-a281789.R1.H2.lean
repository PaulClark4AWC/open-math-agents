import OMAReductions.R_oeis_a281789_R1

open OMA.S_oeis_a281789

private lemma sum_eq {x y n : ℕ} (h : x ≤ y) (hit : x ^ 3 + y ^ 3 + 1 = n ^ 3) :
    (x + y) * ((x + y) ^ 2 + 3 * (y - x) ^ 2) + 4 = 4 * n ^ 3 := by
  zify [h]; linarith [show (x : ℤ) ^ 3 + y ^ 3 + 1 = n ^ 3 by exact_mod_cast hit]

private lemma diff_eq {x y n : ℕ} (h : y ≤ x) (hit : x ^ 3 + 1 = y ^ 3 + n ^ 3) :
    (x - y) * ((x - y) ^ 2 + 3 * (x + y) ^ 2) + 4 = 4 * n ^ 3 := by
  zify [h]; linarith [show (x : ℤ) ^ 3 + 1 = y ^ 3 + n ^ 3 by exact_mod_cast hit]

private lemma eq_r {k r s n : ℕ} (hk : 0 < k)
    (hx : k * (k ^ 2 + 3 * r ^ 2) + 4 = 4 * n ^ 3)
    (hy : k * (k ^ 2 + 3 * s ^ 2) + 4 = 4 * n ^ 3) : r = s := by
  have : k * (3 * r ^ 2) = k * (3 * s ^ 2) := by linarith
  have : r ^ 2 = s ^ 2 := by nlinarith
  nlinarith

theorem OMA.solution : OMA.R_oeis_a281789_R1.H2 := by
  intro u up n check
  let a := n - 3 * u
  let b := 9 * u ^ 3 - 1
  let c := n + 3 * u
  let d := 9 * u ^ 3 + 1
  have hu3 : u ≤ u ^ 3 := by simpa using Nat.pow_le_pow_right up (show 1 ≤ 3 by decide)
  have h9 : 9 * u ^ 3 ≤ n := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right up (show 3 ≤ 4 by decide))
  have pair : min a b ^ 3 + max a b ^ 3 + 1 = n ^ 3 := by
    have h1 : (a : ℤ) = 9 * (u : ℤ) ^ 4 - 3 * u := by
      dsimp [a, n]; rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have h2 : (b : ℤ) = 9 * (u : ℤ) ^ 3 - 1 := by
      dsimp [b]; rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have hab : a ^ 3 + b ^ 3 + 1 = n ^ 3 := by zify; rw [h1, h2]; dsimp [n]; ring
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]; exact hab
    · rw [min_eq_right h, max_eq_left h]; linarith
  have sec : c ^ 3 + 1 = d ^ 3 + n ^ 3 := by dsimp [c, d, n]; ring
  have opt (k r : ℕ) (hk : 0 < k) (hp : k % 2 = r % 2) (ht : k * (k ^ 2 + 3 * r ^ 2) + 4 = 4 * n ^ 3) :
      (k = n - 1 ∧ r = n + 1) ∨ (k = a + b ∧ r = max a b - min a b) ∨ (k = c - d ∧ r = c + d) := by
    rcases check k r hk hp ht with t | t | t
    · have hk1 : k = n - 1 := by omega
      exact Or.inl ⟨hk1, eq_r hk ht (hk1 ▸ diff_eq (show 1 ≤ n by omega) (by ring))⟩
    · have hk2 : k = min a b + max a b := by omega
      exact Or.inr <| Or.inl ⟨by omega, eq_r hk ht (hk2 ▸ sum_eq min_le_max pair)⟩
    · have hk3 : k = c - d := by dsimp [c, d]; omega
      exact Or.inr <| Or.inr ⟨hk3, eq_r hk ht (hk3 ▸ diff_eq (show d ≤ c by dsimp [c, d]; omega) sec)⟩
  have hn3 : 0 < n ^ 3 := by positivity
  have sums : {p : ℕ × ℕ | 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1 ^ 3 + p.2 ^ 3 = n ^ 3 - 1} =
      {(min a b, max a b)} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, hxy, h⟩
      have := opt (x + y) (y - x) (by omega) (by omega) (sum_eq hxy (by omega))
      omega
    · rintro ⟨rfl, rfl⟩
      exact ⟨by omega, min_le_max, by omega⟩
  have diffs : {p : ℕ × ℕ | 1 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ^ 3 = p.2 ^ 3 + (n ^ 3 - 1)} =
      {(n, 1), (c, d)} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hy, hyx, h⟩
      have := opt (x - y) (x + y) (by omega) (by omega) (diff_eq hyx.le (by omega))
      omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨le_rfl, by omega, by omega⟩
      · exact ⟨by omega, by dsimp [c, d]; omega, by omega⟩
  unfold IsTerm
  rw [sums, diffs]
  exact ⟨by omega, Set.ncard_singleton _, Set.ncard_pair (by intro h; have := congrArg Prod.fst h; dsimp [c] at this; omega)⟩
