import AmplitudeValue

open scoped BigOperators

namespace GraphAmplitude

def adjBool (i j : Fin 10) : Bool := decide (T.Adj i j)

theorem adjBool_symm (i j : Fin 10) : adjBool i j=adjBool j i := by
  unfold adjBool
  by_cases h : T.Adj i j
  · simp [h,h.symm]
  · have h' : ¬ T.Adj j i := fun e => h e.symm
    simp [h,h']

theorem adjBool_loop (i : Fin 10) : adjBool i i=false := by
  simp [adjBool]

abbrev BoolDart := {e : Fin 10 × Fin 10 // adjBool e.1 e.2=true}

def boolDart : BoolDart ≃ Dart where
  toFun e := ⟨e.val,of_decide_eq_true e.property⟩
  invFun e := ⟨e.val,decide_eq_true e.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def boolReverse (e : BoolDart) : BoolDart :=
  ⟨(e.val.2,e.val.1),(adjBool_symm e.val.2 e.val.1).trans e.property⟩

theorem boolDart_reverse (e : BoolDart) : boolDart (boolReverse e)=reverse (boolDart e) := rfl

theorem boolDart_congr (σ : Equiv.Perm BoolDart) (e : BoolDart) :
    boolDart.permCongr σ (boolDart e)=boolDart (σ e) := by
  simp

theorem boolProduct [Fintype BoolDart] [DecidablePred (fun e : BoolDart => e.val.1<e.val.2)]
    (f : Dart → ℂ) :
    (∏ e ∈ Finset.univ.filter (fun e : BoolDart => e.val.1<e.val.2), f (boolDart e)) =
      ∏ e ∈ oriented, f e := by
  classical
  apply Finset.prod_bij (fun e _ => boolDart e)
  · intro e he
    unfold oriented
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩
  · intro e _ f _ hef
    exact boolDart.injective hef
  · intro e he
    refine ⟨boolDart.symm e,?_,boolDart.apply_symm_apply e⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2⟩
  · intro e _
    rfl

theorem boolSum [Fintype (Equiv.Perm BoolDart)]
    [DecidablePred (fun σ : Equiv.Perm BoolDart => ∀ e : BoolDart, (σ e).val.1=e.val.1)]
    (f : Equiv.Perm Dart → ℂ) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm BoolDart => ∀ e : BoolDart, (σ e).val.1=e.val.1),
      f (boolDart.permCongr σ)) =
      ∑ σ ∈ preserving, f σ := by
  classical
  apply Finset.sum_bij (fun σ _ => boolDart.permCongr σ)
  · intro σ hσ
    simp only [preserving,Finset.mem_filter,Finset.mem_univ,true_and]
    intro d
    obtain ⟨e,rfl⟩ := boolDart.surjective d
    rw [boolDart_congr]
    exact (Finset.mem_filter.mp hσ).2 e
  · intro σ _ τ _ h
    exact boolDart.permCongr.injective h
  · intro σ hσ
    obtain ⟨τ,rfl⟩ := boolDart.permCongr.surjective σ
    refine ⟨τ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    intro d
    have h := (Finset.mem_filter.mp hσ).2 (boolDart d)
    rw [boolDart_congr] at h
    exact h
  · intro σ _
    rfl

theorem boolAmplitude [Fintype BoolDart] [Fintype (Equiv.Perm BoolDart)]
    [DecidablePred (fun e : BoolDart => e.val.1<e.val.2)]
    [DecidablePred (fun σ : Equiv.Perm BoolDart => ∀ e : BoolDart, (σ e).val.1=e.val.1)] :
    let ed := Finset.univ.filter (fun e : BoolDart => e.val.1<e.val.2)
    let ps := Finset.univ.filter (fun σ : Equiv.Perm BoolDart => ∀ e : BoolDart, (σ e).val.1=e.val.1)
    let v := Psi ∘ boolDart
    (∑ σ ∈ ps, ∏ e ∈ ed, bracket (v (σ e)) (v (σ (boolReverse e)))) /
      (∏ e ∈ ed, bracket (v e) (v (boolReverse e))) = num Psi/den Psi := by
  dsimp only
  have hden :
      (∏ e ∈ Finset.univ.filter (fun e : BoolDart => e.val.1<e.val.2),
        bracket (Psi (boolDart e)) (Psi (boolDart (boolReverse e)))) = den Psi := by
    simp_rw [boolDart_reverse]
    exact boolProduct (fun e => bracket (Psi e) (Psi (reverse e)))
  have hnum :
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm BoolDart => ∀ e : BoolDart, (σ e).val.1=e.val.1),
        ∏ e ∈ Finset.univ.filter (fun e : BoolDart => e.val.1<e.val.2),
          bracket (Psi (boolDart (σ e))) (Psi (boolDart (σ (boolReverse e))))) = num Psi := by
    calc
      _ = ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm BoolDart => ∀ e : BoolDart, (σ e).val.1=e.val.1),
          ∏ e ∈ oriented,
            bracket (Psi (boolDart.permCongr σ e)) (Psi (boolDart.permCongr σ (reverse e))) := by
        apply Finset.sum_congr rfl
        intro σ _
        rw [←boolProduct (fun e => bracket (Psi (boolDart.permCongr σ e)) (Psi (boolDart.permCongr σ (reverse e))))]
        apply Finset.prod_congr rfl
        intro e _
        rw [←boolDart_reverse,boolDart_congr,boolDart_congr]
      _ = _ := boolSum (fun σ => ∏ e ∈ oriented, bracket (Psi (σ e)) (Psi (σ (reverse e))))
  simp only [Function.comp_apply]
  rw [hnum,hden]

end GraphAmplitude
