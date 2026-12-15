import Target

open scoped BigOperators

private theorem halfUnionPair {n : ℕ} (F : Family n) (h : unionDeficitAtLeast F 2 1)
    (A : Finset (Fin n)) (hA : A ∈ F) : Aᶜ ∉ F := by
  classical
  intro hCompl
  let parts : Fin 2 → Finset (Fin n) := ![A, Aᶜ]
  have member : ∀ i, parts i ∈ F := by
    intro i
    have casesI : i = 0 ∨ i = 1 := by omega
    obtain rfl | rfl := casesI
    · exact hA
    · exact hCompl
  have full : Finset.univ.biUnion parts = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    by_cases hx : x ∈ A
    · exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, hx⟩
    · exact Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, by simpa [parts] using hx⟩
  have bound := h parts member
  rw [full, Finset.card_univ, Fintype.card_fin] at bound
  omega

theorem wishpool_solution : wishpool_target_prop := by
  classical
  constructor
  · intro n _ F hF
    let complements := F.image (fun A => Aᶜ)
    have separate : Disjoint F complements := by
      rw [Finset.disjoint_left]
      intro X hX hx
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hx
      exact halfUnionPair F hF A hA hX
    have complementCard : complements.card = F.card :=
      Finset.card_image_of_injective _ compl_injective
    have total : (F ∪ complements).card ≤ ((Finset.univ : Finset (Fin n)).powerset).card :=
      Finset.card_le_card fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _)
    rw [Finset.card_union_of_disjoint separate, complementCard, Finset.card_powerset,
      Finset.card_univ, Fintype.card_fin] at total
    omega
  · intro n r hn _ x
    dsimp only
    constructor
    · intro A hA
      have contained : Finset.univ.biUnion A ⊆ Finset.univ.erase x := by
        intro y hy
        obtain ⟨i, _, hyi⟩ := Finset.mem_biUnion.mp hy
        exact Finset.mem_powerset.mp (hA i) hyi
      have hcard := Finset.card_le_card contained
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin] at hcard
      omega
    · rw [Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
        Fintype.card_fin, ← Nat.pow_succ']
      congr 1
      omega
