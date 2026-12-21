import OMAReductions.R_AndrewsCurtis_andrews_curtis_conjecture_R3

/-
Functoriality of Andrews-Curtis equivalence under injective slot embeddings.

Every Andrews-Curtis equivalence between m-tuples of relators transports along an injective
placement of slots Fin m -> Fin n and any group homomorphism FreeGroup (Fin m) ->* FreeGroup (Fin n),
leaving all unused coordinates unchanged.
-/

open AndrewsCurtis Function Relation

private noncomputable def embTuple {m n : ℕ} (e : Fin m → Fin n)
    (f : FreeGroup (Fin m) →* FreeGroup (Fin n)) (bg : RelatorTuple n)
    (w : RelatorTuple m) : RelatorTuple n := by
  classical
  exact fun j => if h : ∃ k, e k = j then f (w h.choose) else bg j

private lemma embTuple_apply_eq {m n : ℕ} (e : Fin m → Fin n) (he : Injective e)
    (f : FreeGroup (Fin m) →* FreeGroup (Fin n)) (bg : RelatorTuple n)
    (w : RelatorTuple m) (i : Fin m) :
    embTuple e f bg w (e i) = f (w i) := by
  classical
  have hex : ∃ k, e k = e i := ⟨i, rfl⟩
  have hch : hex.choose = i := he hex.choose_spec
  simp only [embTuple, dif_pos hex, hch]

private lemma embTuple_update {m n : ℕ} (e : Fin m → Fin n) (he : Injective e)
    (f : FreeGroup (Fin m) →* FreeGroup (Fin n)) (bg : RelatorTuple n)
    (u : RelatorTuple m) (i : Fin m) (x : FreeGroup (Fin m)) :
    embTuple e f bg (update u i x) = update (embTuple e f bg u) (e i) (f x) := by
  classical
  funext j
  by_cases hji : j = e i
  · subst hji
    rw [embTuple_apply_eq e he f bg _ i, update_self, update_self]
  · rw [update_of_ne hji]
    by_cases hex : ∃ k, e k = j
    · have hki : hex.choose ≠ i := fun h => hji (by rw [← hex.choose_spec, h])
      simp only [embTuple, dif_pos hex, update_of_ne hki]
    · simp only [embTuple, dif_neg hex]

theorem OMA.solution : OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R3.H2 := by
  classical
  intro m n e he f u v a b huv ha hb hrest
  have hau : embTuple e f a u = a := by
    funext j
    by_cases hex : ∃ k, e k = j
    · simp only [embTuple, dif_pos hex, ← ha hex.choose, hex.choose_spec]
    · simp only [embTuple, dif_neg hex]
  have hbv : embTuple e f a v = b := by
    funext j
    by_cases hex : ∃ k, e k = j
    · simp only [embTuple, dif_pos hex, ← hb hex.choose, hex.choose_spec]
    · simp only [embTuple, dif_neg hex, hrest j hex]
  rw [← hau, ← hbv]
  clear ha hb hrest hau hbv b
  induction huv with
  | refl x => exact EqvGen.refl _
  | symm x y _ ih => exact EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2
  | rel x y hm =>
    apply EqvGen.rel
    cases hm with
    | invert i =>
      rw [embTuple_update e he f a x i (x i)⁻¹, map_inv, ← embTuple_apply_eq e he f a x i]
      exact Move.invert (embTuple e f a x) (e i)
    | multiply i j hij =>
      rw [embTuple_update e he f a x i (x i * x j), map_mul,
          ← embTuple_apply_eq e he f a x i, ← embTuple_apply_eq e he f a x j]
      exact Move.multiply (embTuple e f a x) (e i) (e j) (he.ne hij)
    | swap i j =>
      have hswap : embTuple e f a (fun k => x (Equiv.swap i j k)) =
          fun k => embTuple e f a x (Equiv.swap (e i) (e j) k) := by
        funext k
        by_cases hki : k = e i
        · subst hki
          rw [Equiv.swap_apply_left, embTuple_apply_eq e he f a _ i,
              embTuple_apply_eq e he f a x j, Equiv.swap_apply_left]
        · by_cases hkj : k = e j
          · subst hkj
            rw [Equiv.swap_apply_right, embTuple_apply_eq e he f a _ j,
                embTuple_apply_eq e he f a x i, Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
            by_cases hex : ∃ l, e l = k
            · have hli : hex.choose ≠ i := fun h => hki (by rw [← hex.choose_spec, h])
              have hlj : hex.choose ≠ j := fun h => hkj (by rw [← hex.choose_spec, h])
              simp only [embTuple, dif_pos hex, Equiv.swap_apply_of_ne_of_ne hli hlj]
            · simp only [embTuple, dif_neg hex]
      rw [hswap]
      exact Move.swap (embTuple e f a x) (e i) (e j)
    | conjugate i w =>
      rw [embTuple_update e he f a x i (w * x i * w⁻¹), map_mul, map_mul, map_inv,
          ← embTuple_apply_eq e he f a x i]
      exact Move.conjugate (embTuple e f a x) (e i) (f w)
