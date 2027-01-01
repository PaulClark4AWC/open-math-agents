import OMAStatements.S_arxiv_1812_03714_c2

-- Reduction arxiv-1812.03714-c2.R1 of the corrected statement arxiv-1812.03714-c2.
-- Credit: @PaulClark4AWC
--
-- Proved here, with no gaps: the whole order-theoretic half of the statement (parts 1 to 7) and
-- the unitarity of every element of G(de, e, n).
-- * Part 1: the two-element antichain `Unit ⊕ Unit` refutes the parent formula.
-- * Parts 5 and 6: binary meets (joins) give meets (joins) of all finite nonempty sets, by
--   induction, since the meet of `insert a T` is the meet of `a` and the meet of `T`.
-- * Parts 2 and 7: with all binary meets, two elements with a common upper bound have a join,
--   namely the meet of the finite nonempty set of their upper bounds; a greatest element is such a
--   common upper bound.
-- * Parts 3 and 4: conversely, if pairs with an upper bound have joins and `f, g` have a lower
--   bound, then the finite set of lower bounds of `{f, g}` (bounded above by `f`) has a join,
--   which is the meet of `f` and `g`; with `⊥` every pair has a lower bound.
-- * Unitarity: a monomial matrix whose entries are roots of unity satisfies `M Mᴴ = 1`.
-- Left: H1 the order formula |G(de, e, n)| = d^n e^(n-1) n!; H2 the membership, relation and
-- transpose facts for the Corran–Picantin matrices t_i, s_j; H3 that they generate G(e, e, n).

open OMA.S_arxiv_1812_03714_c2
open scoped Matrix

namespace OMA.R_arxiv_1812_03714_c2_R1

/-- The order of `G(de, e, n)`. -/
def H1 : Prop :=
  ∀ (d e n : ℕ), 1 ≤ d → 1 ≤ e → 1 ≤ n →
    Nat.card (gSub d e n) = d ^ n * e ^ (n - 1) * n.factorial

/-- The Corran–Picantin matrices lie in `G(e, e, n)`, satisfy relations (1)–(6), and the transpose
anti-involution behaves as stated. -/
def H2 : Prop :=
  ∀ (e n : ℕ), 1 ≤ e → 2 ≤ n →
    (∀ i : ZMod e, isGenMonomial 1 e n (cpT e n i)) ∧
    (∀ j : Fin (n - 2), isGenMonomial 1 e n (cpS n j)) ∧
    (∀ i j : ZMod e, cpT e n i * cpT e n (i - 1) = cpT e n j * cpT e n (j - 1)) ∧
    (∀ (i : ZMod e) (h : 0 < n - 2),
      cpT e n i * cpS n ⟨0, h⟩ * cpT e n i = cpS n ⟨0, h⟩ * cpT e n i * cpS n ⟨0, h⟩) ∧
    (∀ (i : ZMod e) (j : Fin (n - 2)), 1 ≤ j.val →
      cpS n j * cpT e n i = cpT e n i * cpS n j) ∧
    (∀ (j : Fin (n - 2)) (hj : j.val + 1 < n - 2),
      cpS n j * cpS n ⟨j.val + 1, hj⟩ * cpS n j =
        cpS n ⟨j.val + 1, hj⟩ * cpS n j * cpS n ⟨j.val + 1, hj⟩) ∧
    (∀ (j₁ j₂ : Fin (n - 2)), j₁.val + 1 < j₂.val ∨ j₂.val + 1 < j₁.val →
      cpS n j₁ * cpS n j₂ = cpS n j₂ * cpS n j₁) ∧
    (∀ i : ZMod e, cpT e n i ^ 2 = 1) ∧
    (∀ j : Fin (n - 2), cpS n j ^ 2 = 1) ∧
    (∀ M : Matrix (Fin n) (Fin n) ℂ, isGenMonomial 1 e n M → isGenMonomial 1 e n M.transpose) ∧
    (∀ i : ZMod e, (cpT e n i).transpose = cpT e n (-i)) ∧
    (∀ j : Fin (n - 2), (cpS n j).transpose = cpS n j)

/-- The Corran–Picantin matrices generate `G(e, e, n)`. -/
def H3 : Prop :=
  ∀ (e n : ℕ), 1 ≤ e → 2 ≤ n →
    Subgroup.closure
      {g : Matrix.GeneralLinearGroup (Fin n) ℂ |
        (∃ i : ZMod e, g.val = cpT e n i) ∨ (∃ j : Fin (n - 2), g.val = cpS n j)} =
      gSub 1 e n

section Poset

variable {S : Type} [PartialOrder S]

lemma glb_insert {a m m' : S} {T : Set S} (hm : IsGLB T m) (hm' : IsGLB ({a, m} : Set S) m') :
    IsGLB (insert a T) m' := by
  constructor
  · intro x hx
    rcases hx with rfl | hx
    · exact hm'.1 (by simp)
    · exact le_trans (hm'.1 (Set.mem_insert_of_mem _ rfl)) (hm.1 hx)
  · intro y hy
    apply hm'.2
    intro z hz
    rcases hz with rfl | hz
    · exact hy (Set.mem_insert _ _)
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      exact hm.2 (fun x hx => hy (Set.mem_insert_of_mem _ hx))

lemma lub_insert {a m m' : S} {T : Set S} (hm : IsLUB T m) (hm' : IsLUB ({a, m} : Set S) m') :
    IsLUB (insert a T) m' := by
  constructor
  · intro x hx
    rcases hx with rfl | hx
    · exact hm'.1 (by simp)
    · exact le_trans (hm.1 hx) (hm'.1 (Set.mem_insert_of_mem _ rfl))
  · intro y hy
    apply hm'.2
    intro z hz
    rcases hz with rfl | hz
    · exact hy (Set.mem_insert _ _)
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      exact hm.2 (fun x hx => hy (Set.mem_insert_of_mem _ hx))

lemma finite_glb (h : ∀ f g : S, ∃ m, IsGLB ({f, g} : Set S) m) {T : Finset S} (hT : T.Nonempty) :
    ∃ m, IsGLB (T : Set S) m := by
  induction hT using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, by rw [Finset.coe_singleton]; exact isGLB_singleton⟩
  | cons a T ha hT ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨m', hm'⟩ := h a m
    exact ⟨m', by rw [Finset.coe_cons]; exact glb_insert hm hm'⟩

lemma finite_lub (h : ∀ f g : S, ∃ j, IsLUB ({f, g} : Set S) j) {T : Finset S} (hT : T.Nonempty) :
    ∃ j, IsLUB (T : Set S) j := by
  induction hT using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, by rw [Finset.coe_singleton]; exact isLUB_singleton⟩
  | cons a T ha hT ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨m', hm'⟩ := h a m
    exact ⟨m', by rw [Finset.coe_cons]; exact lub_insert hm hm'⟩

/-- Joins of bounded pairs give joins of bounded finite nonempty sets. -/
lemma finite_lub_bounded
    (h : ∀ f g : S, (∃ j, IsLUB ({f, g} : Set S) j) ∨ upperBounds ({f, g} : Set S) = ∅)
    (b : S) {T : Finset S} (hT : T.Nonempty) : (∀ x ∈ T, x ≤ b) → ∃ j, IsLUB (T : Set S) j := by
  induction hT using Finset.Nonempty.cons_induction with
  | singleton a => intro _; exact ⟨a, by rw [Finset.coe_singleton]; exact isLUB_singleton⟩
  | cons a T ha hT ih =>
    intro hb
    obtain ⟨m, hm⟩ := ih (fun x hx => hb x (Finset.mem_cons_of_mem hx))
    have hmb : m ≤ b := hm.2 (fun x hx => hb x (Finset.mem_cons_of_mem hx))
    rcases h a m with ⟨m', hm'⟩ | he
    · exact ⟨m', by rw [Finset.coe_cons]; exact lub_insert hm hm'⟩
    · exfalso
      have : b ∈ upperBounds ({a, m} : Set S) := by
        intro x hx
        rcases hx with rfl | hx
        · exact hb x (Finset.mem_cons_self _ _)
        · rw [Set.mem_singleton_iff] at hx; subst hx; exact hmb
      rw [he] at this
      exact this

/-- With all binary meets, a pair with a common upper bound has a join. -/
lemma lub_of_meets [Fintype S] (h : ∀ f g : S, ∃ m, IsGLB ({f, g} : Set S) m) (f g : S)
    (hu : (upperBounds ({f, g} : Set S)).Nonempty) : ∃ j, IsLUB ({f, g} : Set S) j := by
  classical
  let U : Finset S := Finset.univ.filter (fun x => x ∈ upperBounds ({f, g} : Set S))
  have hU : U.Nonempty := by
    obtain ⟨b, hb⟩ := hu
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  obtain ⟨m, hm⟩ := finite_glb h hU
  refine ⟨m, ?_, ?_⟩
  · intro x hx
    apply hm.2
    intro y hy
    have hy' : y ∈ upperBounds ({f, g} : Set S) := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    exact hy' hx
  · intro y hy
    exact hm.1 (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩))

lemma part2 [Fintype S] (h : ∀ f g : S, ∃ m, IsGLB ({f, g} : Set S) m) :
    ∀ f g : S, (∃ j, IsLUB ({f, g} : Set S) j) ∨ upperBounds ({f, g} : Set S) = ∅ := by
  intro f g
  by_cases hu : (upperBounds ({f, g} : Set S)).Nonempty
  · exact Or.inl (lub_of_meets h f g hu)
  · exact Or.inr (Set.not_nonempty_iff_eq_empty.mp hu)

lemma part3 [Fintype S] :
    (∀ f g : S, ∃ m, IsGLB ({f, g} : Set S) m) ↔
      ((∀ f g : S, (∃ j, IsLUB ({f, g} : Set S) j) ∨ upperBounds ({f, g} : Set S) = ∅) ∧
        (∀ f g : S, (lowerBounds ({f, g} : Set S)).Nonempty)) := by
  classical
  constructor
  · intro h
    refine ⟨part2 h, fun f g => ?_⟩
    obtain ⟨m, hm⟩ := h f g
    exact ⟨m, hm.1⟩
  · rintro ⟨hj, hl⟩ f g
    let L : Finset S := Finset.univ.filter (fun x => x ∈ lowerBounds ({f, g} : Set S))
    have hL : L.Nonempty := by
      obtain ⟨b, hb⟩ := hl f g
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
    have hLf : ∀ x ∈ L, x ≤ f := by
      intro x hx
      have hx' : x ∈ lowerBounds ({f, g} : Set S) := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      exact hx' (by simp)
    obtain ⟨j, hj'⟩ := finite_lub_bounded hj f hL hLf
    have hjL : j ∈ lowerBounds ({f, g} : Set S) := by
      intro y hy
      apply hj'.2
      intro x hx
      have hx' : x ∈ lowerBounds ({f, g} : Set S) := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      exact hx' hy
    refine ⟨j, hjL, ?_⟩
    intro y hy
    exact hj'.1 (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩))

lemma part5 : (∀ f g : S, ∃ m, IsGLB ({f, g} : Set S) m) ↔
    (∀ T : Finset S, T.Nonempty → ∃ m, IsGLB (T : Set S) m) := by
  classical
  constructor
  · intro h T hT; exact finite_glb h hT
  · intro h f g
    obtain ⟨m, hm⟩ := h {f, g} (by simp)
    exact ⟨m, by simpa using hm⟩

lemma part6 : (∀ f g : S, ∃ j, IsLUB ({f, g} : Set S) j) ↔
    (∀ T : Finset S, T.Nonempty → ∃ j, IsLUB (T : Set S) j) := by
  classical
  constructor
  · intro h T hT; exact finite_lub h hT
  · intro h f g
    obtain ⟨m, hm⟩ := h {f, g} (by simp)
    exact ⟨m, by simpa using hm⟩

lemma part7 [Fintype S] (h : ∀ f g : S, ∃ m, IsGLB ({f, g} : Set S) m)
    (ht : ∃ t : S, IsLUB (Set.univ : Set S) t) : ∀ f g : S, ∃ j, IsLUB ({f, g} : Set S) j := by
  intro f g
  obtain ⟨t, ht⟩ := ht
  apply lub_of_meets h f g
  exact ⟨t, fun x _ => ht.1 (Set.mem_univ x)⟩

lemma part4 [Fintype S] [OrderBot S] :
    (∀ f g : S, ∃ m, IsGLB ({f, g} : Set S) m) ↔
      (∀ f g : S, (∃ j, IsLUB ({f, g} : Set S) j) ∨ upperBounds ({f, g} : Set S) = ∅) := by
  rw [part3]
  exact ⟨fun h => h.1, fun h => ⟨h, fun f g => ⟨⊥, fun x _ => bot_le⟩⟩⟩

end Poset

/-- The two-element antichain refutes the parent formula. -/
lemma part1 : ¬ (∀ (S : Type) [Fintype S] [PartialOrder S],
      (∀ f g : S, ∃ m, IsGLB ({f, g} : Set S) m) ↔
        (∀ f g : S, (∃ j, IsLUB ({f, g} : Set S) j) ∨ upperBounds ({f, g} : Set S) = ∅)) := by
  intro H
  have hR : ∀ f g : Unit ⊕ Unit, (∃ j, IsLUB ({f, g} : Set (Unit ⊕ Unit)) j) ∨
      upperBounds ({f, g} : Set (Unit ⊕ Unit)) = ∅ := by
    intro f g
    by_cases hfg : f = g
    · subst hfg; left; exact ⟨f, by simpa using isLUB_singleton⟩
    · right
      ext x
      simp only [upperBounds_insert, upperBounds_singleton, Set.mem_inter_iff, Set.mem_Ici,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hf hg
      apply hfg
      rcases f with ⟨⟩ | ⟨⟩ <;> rcases g with ⟨⟩ | ⟨⟩ <;> rcases x with ⟨⟩ | ⟨⟩ <;> simp_all
  obtain ⟨m, hm⟩ := (H (Unit ⊕ Unit)).2 hR (Sum.inl ()) (Sum.inr ())
  have h1 : m ≤ Sum.inl () := hm.1 (by simp)
  have h2 : m ≤ Sum.inr () := hm.1 (by simp)
  rcases m with ⟨⟩ | ⟨⟩ <;> simp_all

/-- Every element of `G(de, e, n)` is unitary. -/
lemma unitary (d e n : ℕ) (hd : 1 ≤ d) (he : 1 ≤ e) (g : gSub d e n) :
    g.val.val * (g.val.val).conjTranspose = 1 := by
  obtain ⟨π, v, hv, -, hM⟩ : isGenMonomial d e n g.val.val := g.2
  have hn : ∀ i, v i * star (v i) = 1 := by
    intro i
    have h := Complex.norm_eq_one_of_pow_eq_one (hv i) (Nat.mul_ne_zero (by omega) (by omega))
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
    simp
  rw [hM]
  ext i k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (π i)]
  · by_cases hik : i = k
    · subst hik; simpa using hn i
    · have : π k ≠ π i := fun h => hik (π.injective h).symm
      simp [this, hik]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_1812_03714_c2.main := by
  intro h1 h2 h3
  refine ⟨part1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S _ _ h; exact part2 h
  · intro S _ _; exact part3
  · intro S _ _ _; exact part4
  · intro S _ _; exact part5
  · intro S _ _; exact part6
  · intro S _ _ h ht; exact part7 h ht
  · intro d e n hd he hn
    exact ⟨unitary d e n hd he, h1 d e n hd he hn⟩
  · intro e n he hn
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h2 e n he hn
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, h3 e n he hn, a10, a11, a12⟩

end OMA.R_arxiv_1812_03714_c2_R1
