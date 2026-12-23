import OMAStatements.S_oeis_a080070

-- Reduction oeis-a080070.R1 of A080070 (symmetric terms of the reflect-plant-reflect sequence).
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- What is proved here: the case n divisible by 3 (n at least 3) is settled in full, and the
-- direction for n in {0, 1, 2, 4} is checked by computation. What is left is split by residue:
-- H1 is the case n = 1 (mod 3), H2 the case n = 2 (mod 3), both for n at least 5.
--
-- Idea for the mod 3 case. Give each node of a forest its type (first among its siblings?,
-- has a next sibling?, is a leaf?). One step of the sequence keeps all old nodes, adds one new
-- first leaf root, and moves every type along a fixed permutation of order 6 on the six types
-- that occur. Hence, at every n = 3k + 3, the number of first leaves with a next sibling exceeds
-- the number of last leaves with a previous sibling by exactly one. Reflection swaps these two
-- kinds of nodes, so a symmetric forest has equal counts. The node counts are taken through an
-- abstract counting function `C` given by its two defining equations; at the end it is
-- instantiated by an explicit recursor term (only the H definitions may be declared here).

namespace OMA.R_oeis_a080070_R1

open OMA.S_oeis_a080070 OMA.S_oeis_a080070.BT

/-- No term with index at least 5 and index congruent to 1 mod 3 is symmetric. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n % 3 = 1 → ¬ (((seqT n).word.map not).reverse = (seqT n).word)

/-- No term with index at least 5 and index congruent to 2 mod 3 is symmetric. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n % 3 = 2 → ¬ (((seqT n).word.map not).reverse = (seqT n).word)

-- Basic facts about the platform definitions

theorem word_fappend' (a b : BT) : (fappend a b).word = a.word ++ b.word := by
  induction a with
  | leaf => simp [fappend, word]
  | node l r _ ihr => simp [fappend, word, ihr]

theorem word_refl' (t : BT) : (BT.refl t).word = (t.word.map not).reverse := by
  induction t with
  | leaf => simp [BT.refl, word]
  | node l r ihl ihr => simp [BT.refl, word_fappend', word, ihl, ihr]

/-- Words followed by `false` decode uniquely: `word s ++ false :: a` determines `s` and `a`. -/
theorem word_code' (s : BT) : ∀ (t : BT) (a b : List Bool),
    s.word ++ false :: a = t.word ++ false :: b → s = t ∧ a = b := by
  induction s with
  | leaf =>
    intro t a b h
    cases t with
    | leaf => simpa [word] using h
    | node l r => simp [word] at h
  | node l r ihl ihr =>
    intro t a b h
    cases t with
    | leaf => simp [word] at h
    | node l' r' =>
      simp only [word, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h2⟩ := ihl l' _ _ h
      try simp only [List.cons.injEq, true_and] at h2
      obtain ⟨rfl, rfl⟩ := ihr r' _ _ h2
      exact ⟨rfl, rfl⟩

theorem word_inj' {s t : BT} (h : s.word = t.word) : s = t :=
  (word_code' s t [] [] (by rw [h])).1

-- Being a leaf, read off the word

theorem isEmpty_leaf : (leaf : BT).word.isEmpty = true := rfl

theorem isEmpty_node (a b : BT) : (node a b).word.isEmpty = false := by
  simp [word]

theorem isEmpty_mirror (t : BT) : (mirror t).word.isEmpty = t.word.isEmpty := by
  cases t <;> simp [mirror, word]

theorem isEmpty_fappend (X Y : BT) :
    (fappend X Y).word.isEmpty = (X.word.isEmpty && Y.word.isEmpty) := by
  cases X <;> simp [fappend, word]

theorem isEmpty_refl (t : BT) : (BT.refl t).word.isEmpty = t.word.isEmpty := by
  cases t <;> simp [BT.refl, isEmpty_fappend, word]

/- Node type counts, through an abstract counting function.
`C f p q t` counts the nodes of `t` whose type `(first, hasNext, leaf)` satisfies `f`, when the
root list of `t` sits inside a longer sibling list: `p` = something comes before it, `q` =
something comes after it. -/

theorem seqT_succ (n : ℕ) : seqT (n + 1) = node leaf (mirror (BT.refl (seqT n))) := by
  simp [seqT, mirror]

theorem cnt_fappend {C : (Bool → Bool → Bool → Bool) → Bool → Bool → BT → ℕ}
    (hC0 : ∀ f p q, C f p q leaf = 0)
    (hC1 : ∀ f p q l r, C f p q (node l r) =
      (if f (!p) (!r.word.isEmpty || q) l.word.isEmpty then 1 else 0) + C f false false l
        + C f true q r)
    (f : Bool → Bool → Bool → Bool) (p q : Bool) (X Y : BT) :
    C f p q (fappend X Y) = C f p (q || !Y.word.isEmpty) X + C f (p || !X.word.isEmpty) q Y := by
  induction X generalizing p with
  | leaf => simp [fappend, hC0, isEmpty_leaf]
  | node l r _ ihr =>
    rw [fappend, hC1, hC1, ihr, isEmpty_fappend, isEmpty_node]
    simp only [Bool.not_false, Bool.or_true, Bool.true_or]
    have : (!(r.word.isEmpty && Y.word.isEmpty) || q)
        = (!r.word.isEmpty || (q || !Y.word.isEmpty)) := by
      cases r.word.isEmpty <;> cases Y.word.isEmpty <;> cases q <;> rfl
    rw [this]; omega

/-- Reflection reverses every sibling list: type `(a, b, c)` becomes `(!b, !a, c)`. -/
theorem cnt_refl {C : (Bool → Bool → Bool → Bool) → Bool → Bool → BT → ℕ}
    (hC0 : ∀ f p q, C f p q leaf = 0)
    (hC1 : ∀ f p q l r, C f p q (node l r) =
      (if f (!p) (!r.word.isEmpty || q) l.word.isEmpty then 1 else 0) + C f false false l
        + C f true q r)
    (f : Bool → Bool → Bool → Bool) (p q : Bool) (t : BT) :
    C f p q (BT.refl t) = C (fun a b c => f (!b) (!a) c) q p t := by
  induction t generalizing p q with
  | leaf => simp [BT.refl, hC0]
  | node l r ihl ihr =>
    rw [BT.refl, cnt_fappend hC0 hC1, ihr, hC1, hC1, hC0, isEmpty_node, isEmpty_leaf,
      isEmpty_refl, isEmpty_refl, ihl]
    simp only [Bool.not_true, Bool.not_false, Bool.false_or, Bool.or_true, Bool.not_not]
    have : (!(p || !r.word.isEmpty)) = (!(!r.word.isEmpty || p)) := by
      cases p <;> cases r.word.isEmpty <;> rfl
    rw [this]; omega

/-- The binary mirror: type `(a, b, c)` becomes `(!a, !c, !b)`; the outer first-flag flips. -/
theorem cnt_mirror {C : (Bool → Bool → Bool → Bool) → Bool → Bool → BT → ℕ}
    (hC0 : ∀ f p q, C f p q leaf = 0)
    (hC1 : ∀ f p q l r, C f p q (node l r) =
      (if f (!p) (!r.word.isEmpty || q) l.word.isEmpty then 1 else 0) + C f false false l
        + C f true q r)
    (f : Bool → Bool → Bool → Bool) (p : Bool) (t : BT) :
    C f p false (mirror t) = C (fun a b c => f (!a) (!c) (!b)) (!p) false t := by
  induction t generalizing p with
  | leaf => simp [mirror, hC0]
  | node l r ihl ihr =>
    rw [mirror, hC1, hC1, ihl, ihr, isEmpty_mirror, isEmpty_mirror]
    simp only [Bool.not_not, Bool.not_true, Bool.not_false, Bool.or_false]
    omega

theorem cnt_phi {C : (Bool → Bool → Bool → Bool) → Bool → Bool → BT → ℕ}
    (hC0 : ∀ f p q, C f p q leaf = 0)
    (hC1 : ∀ f p q l r, C f p q (node l r) =
      (if f (!p) (!r.word.isEmpty || q) l.word.isEmpty then 1 else 0) + C f false false l
        + C f true q r)
    (f : Bool → Bool → Bool → Bool) (s : BT) :
    C f true false (mirror (BT.refl s)) = C (fun a b c => f b (!c) a) false false s := by
  rw [cnt_mirror hC0 hC1, cnt_refl hC0 hC1]
  simp only [Bool.not_true, Bool.not_not]

/-- One step: the count of `f` at `n + 1` is `[f(1,1,1)]` plus the count of `f ∘ σ` at `n`,
with `σ(a, b, c) = (b, !c, a)`, for `n ≥ 1`. -/
theorem cnt_succ {C : (Bool → Bool → Bool → Bool) → Bool → Bool → BT → ℕ}
    (hC0 : ∀ f p q, C f p q leaf = 0)
    (hC1 : ∀ f p q l r, C f p q (node l r) =
      (if f (!p) (!r.word.isEmpty || q) l.word.isEmpty then 1 else 0) + C f false false l
        + C f true q r)
    (f : Bool → Bool → Bool → Bool) (n : ℕ) (hn : 1 ≤ n) :
    C f false false (seqT (n + 1)) =
      (if f true true true then 1 else 0) + C (fun a b c => f b (!c) a) false false (seqT n) := by
  have hne : (mirror (BT.refl (seqT n))).word.isEmpty = false := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [isEmpty_mirror, isEmpty_refl, seqT_succ, isEmpty_node]
  rw [seqT_succ, hC1, hne, hC0, cnt_phi hC0 hC1]
  simp [isEmpty_leaf]

/-- Six steps: each type on the 6-cycle gains exactly one node. -/
theorem cnt_six {C : (Bool → Bool → Bool → Bool) → Bool → Bool → BT → ℕ}
    (hC0 : ∀ f p q, C f p q leaf = 0)
    (hC1 : ∀ f p q l r, C f p q (node l r) =
      (if f (!p) (!r.word.isEmpty || q) l.word.isEmpty then 1 else 0) + C f false false l
        + C f true q r)
    (f : Bool → Bool → Bool → Bool) (n : ℕ) (hn : 1 ≤ n) :
    C f false false (seqT (n + 6)) = C f false false (seqT n)
      + (if f true true true then 1 else 0) + (if f true false true then 1 else 0)
      + (if f false false true then 1 else 0) + (if f false false false then 1 else 0)
      + (if f false true false then 1 else 0) + (if f true true false then 1 else 0) := by
  rw [show n + 6 = n + 5 + 1 by omega, cnt_succ hC0 hC1 _ _ (by omega),
    show n + 5 = n + 4 + 1 by omega, cnt_succ hC0 hC1 _ _ (by omega),
    show n + 4 = n + 3 + 1 by omega, cnt_succ hC0 hC1 _ _ (by omega),
    show n + 3 = n + 2 + 1 by omega, cnt_succ hC0 hC1 _ _ (by omega),
    show n + 2 = n + 1 + 1 by omega, cnt_succ hC0 hC1 _ _ (by omega),
    cnt_succ hC0 hC1 _ _ hn]
  simp only [Bool.not_not, Bool.not_true, Bool.not_false]
  have hf : (fun a b c => f a b c) = f := rfl
  rw [hf]
  omega

/-- A forest fixed by reflection has as many first leaves with a next sibling as last leaves
with a previous sibling. -/
theorem first_last_of_refl {C : (Bool → Bool → Bool → Bool) → Bool → Bool → BT → ℕ}
    (hC0 : ∀ f p q, C f p q leaf = 0)
    (hC1 : ∀ f p q l r, C f p q (node l r) =
      (if f (!p) (!r.word.isEmpty || q) l.word.isEmpty then 1 else 0) + C f false false l
        + C f true q r)
    (t : BT) (h : BT.refl t = t) :
    C (fun a b c => a && b && c) false false t = C (fun a b c => !a && !b && c) false false t := by
  have := cnt_refl hC0 hC1 (fun a b c => a && b && c) false false t
  rw [h] at this
  rw [this]
  congr 1
  funext a b c
  cases a <;> cases b <;> cases c <;> rfl

theorem first_last_count {C : (Bool → Bool → Bool → Bool) → Bool → Bool → BT → ℕ}
    (hC0 : ∀ f p q, C f p q leaf = 0)
    (hC1 : ∀ f p q l r, C f p q (node l r) =
      (if f (!p) (!r.word.isEmpty || q) l.word.isEmpty then 1 else 0) + C f false false l
        + C f true q r)
    (h3 : C (fun a b c => a && b && c) false false (seqT 3)
      = C (fun a b c => !a && !b && c) false false (seqT 3) + 1)
    (h6 : C (fun a b c => a && b && c) false false (seqT 6)
      = C (fun a b c => !a && !b && c) false false (seqT 6) + 1) (k : ℕ) :
    C (fun a b c => a && b && c) false false (seqT (3 * k + 3))
      = C (fun a b c => !a && !b && c) false false (seqT (3 * k + 3)) + 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · exact h3
    · exact h6
    · have h := ih k (by omega)
      rw [show 3 * (k + 2) + 3 = (3 * k + 3) + 6 by ring, cnt_six hC0 hC1 _ _ (by omega),
        cnt_six hC0 hC1 _ _ (by omega)]
      simp only [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false]
      simp
      omega

/-- For every `n ≥ 3` divisible by 3, the `n`-th term is not symmetric. -/
theorem not_sym_of_three_dvd {C : (Bool → Bool → Bool → Bool) → Bool → Bool → BT → ℕ}
    (hC0 : ∀ f p q, C f p q leaf = 0)
    (hC1 : ∀ f p q l r, C f p q (node l r) =
      (if f (!p) (!r.word.isEmpty || q) l.word.isEmpty then 1 else 0) + C f false false l
        + C f true q r)
    (h3 : C (fun a b c => a && b && c) false false (seqT 3)
      = C (fun a b c => !a && !b && c) false false (seqT 3) + 1)
    (h6 : C (fun a b c => a && b && c) false false (seqT 6)
      = C (fun a b c => !a && !b && c) false false (seqT 6) + 1)
    (n : ℕ) (hd : 3 ∣ n) (hn : 3 ≤ n) :
    ¬ (((seqT n).word.map not).reverse = (seqT n).word) := by
  intro h
  rw [← word_refl'] at h
  have hr := first_last_of_refl hC0 hC1 (seqT n) (word_inj' h)
  obtain ⟨j, rfl⟩ := hd
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have := first_last_count hC0 hC1 h3 h6 k
  rw [show 3 * (k + 1) = 3 * k + 3 by ring] at hr
  omega

/-- The terms 0, 1, 2, 4 are symmetric (finite check). -/
theorem main_if (n : ℕ) (h : n ∈ ({0, 1, 2, 4} : Finset ℕ)) :
    ((seqT n).word.map not).reverse = (seqT n).word := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a080070.main := by
  intro h1 h2 n
  -- the counting function, given by an explicit recursor term; the two base cases are
  -- finite computations
  obtain ⟨C, hC0, hC1, h3, h6⟩ : ∃ C : (Bool → Bool → Bool → Bool) → Bool → Bool → BT → ℕ,
      (∀ f p q, C f p q leaf = 0) ∧
      (∀ f p q l r, C f p q (node l r) =
        (if f (!p) (!r.word.isEmpty || q) l.word.isEmpty then 1 else 0) + C f false false l
          + C f true q r) ∧
      C (fun a b c => a && b && c) false false (seqT 3)
        = C (fun a b c => !a && !b && c) false false (seqT 3) + 1 ∧
      C (fun a b c => a && b && c) false false (seqT 6)
        = C (fun a b c => !a && !b && c) false false (seqT 6) + 1 :=
    ⟨fun f p q t => BT.rec (motive := fun _ => Bool → Bool → ℕ) (fun _ _ => 0)
        (fun l r ihl ihr p q =>
          (if f (!p) (!r.word.isEmpty || q) l.word.isEmpty then 1 else 0) + ihl false false
            + ihr true q) t p q,
      fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, by decide, by decide⟩
  constructor
  · intro hs
    by_contra hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    obtain ⟨n0, n1, n2, n4⟩ := hn
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with hr | hr | hr
    · exact not_sym_of_three_dvd hC0 hC1 h3 h6 n (Nat.dvd_of_mod_eq_zero hr) (by omega) hs
    · exact h1 n (by omega) hr hs
    · exact h2 n (by omega) hr hs
  · exact main_if n

end OMA.R_oeis_a080070_R1
