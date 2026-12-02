import OMAReductions.R_wp_mckay_conjecture_R1

-- Credit: @GearoidDC (formalisation with Codex)

/- The McKay conjecture is due to John McKay. This file formalises only
the Cayley reduction registered by Oceanswave, using the character count
registered by Dugongue. Restriction along an isomorphism preserves degree
and simplicity. The normal-Sylow case then follows from the definition of
the normalizer, and the remaining groups act faithfully by translations.
The general conjecture was proved by Marc Cabanes and Britta Späth.
The category equivalence and group transport lemmas used below are due to
the Mathlib contributors.
-/

open CategoryTheory OMA.S_wp_mckay_conjecture

namespace OMA.McKayCayley

private theorem restrictCharacter {G H : Type} [Group G] [Group H]
    (e : H ≃* G) (p : ℕ) {χ : G → ℂ}
    (hχ : ∃ V : FDRep ℂ G, Simple V ∧ V.character = χ ∧ ¬ p ∣ Module.finrank ℂ V) :
    ∃ W : FDRep ℂ H, Simple W ∧ W.character = χ ∘ e ∧ ¬ p ∣ Module.finrank ℂ W := by
  obtain ⟨V, simple, rfl, degree⟩ := hχ
  let F := (Action.resEquiv (FGModuleCat ℂ) e).functor
  exact ⟨F.obj V, (simple_obj_iff F V).2 simple, rfl, degree⟩

private theorem count_congr {G H : Type} [Group G] [Group H] (e : G ≃* H) (p : ℕ) :
    p'Count G p = p'Count H p := by
  unfold p'Count
  apply Set.BijOn.ncard_eq (f := fun χ : G → ℂ => χ ∘ e.symm)
  refine ⟨fun χ hχ => restrictCharacter e.symm p hχ, ?_, ?_⟩
  · intro χ _ ψ _ h
    funext g
    simpa [Function.comp_apply] using congrFun h (e g)
  · intro χ hχ
    exact ⟨χ ∘ e, restrictCharacter e p hχ, funext fun g => by simp [Function.comp_apply]⟩

private theorem cayley (G : Type) [Group G] [Finite G] :
    ∃ (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))), 3 ≤ n ∧ Nonempty (G ≃* H) := by
  classical
  let _ := Fintype.ofFinite G
  let X := G ⊕ Fin 3
  let e := Fintype.equivFin X
  let f := (Equiv.Perm.sumCongrHom G (Fin 3)).comp
    ((MulAction.toPermHom G G).prod (1 : G →* Equiv.Perm (Fin 3)))
  let g := e.permCongrHom.toMonoidHom.comp f
  have inj : Function.Injective g := by
    intro a b h
    have eq := Equiv.Perm.sumCongrHom_injective (e.permCongrHom.injective h)
    exact MulAction.toPerm_injective (congrArg Prod.fst eq)
  exact ⟨_, g.range, by simp [X], ⟨MonoidHom.ofInjective inj⟩⟩

end OMA.McKayCayley

open OMA.McKayCayley

theorem OMA.solution : OMA.R_wp_mckay_conjecture_R1.H1 := by
  classical
  intro restricted G _ _ p _ P
  by_cases hn : (P : Subgroup G).Normal
  · have ht : Subgroup.normalizer (P : Set G) = ⊤ := Subgroup.normalizer_eq_top_iff.mpr hn
    exact count_congr (Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr ht.symm)) p
  have hd : p ∣ Nat.card G := by
    rcases P.isPGroup'.card_eq_or_dvd with h | h
    · have hbot : (P : Subgroup G) = ⊥ := (P : Subgroup G).eq_bot_of_card_le h.le
      exfalso
      apply hn
      rw [hbot]
      infer_instance
    · exact dvd_trans h (Subgroup.card_subgroup_dvd_card _)
  obtain ⟨n, H, hn3, ⟨e⟩⟩ := cayley G
  let Q : Sylow p H := P.mapSurjective (f := e.toMonoidHom) e.surjective
  have heq : (Q : Subgroup H) = (P : Subgroup G).map e.toMonoidHom := rfl
  have hnorm := (P : Subgroup G).map_normalizer_eq_of_bijective (f := e.toMonoidHom) e.bijective
  have hQ : ¬ (Q : Subgroup H).Normal := by
    intro hQ
    apply hn
    exact (MulEquiv.normal_map_iff (f := e)).mp (heq ▸ hQ)
  let ne := ((Subgroup.normalizer (P : Set G)).equivMapOfInjective e.toMonoidHom
    e.injective).trans (MulEquiv.subgroupCongr hnorm)
  calc
    p'Count G p = p'Count H p := count_congr e p
    _ = p'Count (Subgroup.normalizer (Q : Set H)) p :=
      restricted n H p Q hn3 ((Nat.card_congr e.toEquiv) ▸ hd) hQ
    _ = p'Count (Subgroup.normalizer (P : Set G)) p := (count_congr ne p).symm
