import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

open scoped BigOperators

namespace GraphAmplitude

def parent : Fin 10 → Fin 10 := ![0,0,0,2,2,4,3,3,7,6]

def T : SimpleGraph (Fin 10) :=
  SimpleGraph.fromRel (fun i j => parent j=i)

instance : DecidableRel T.Adj := fun i j => inferInstanceAs (Decidable (i≠j ∧ (parent j=i ∨ parent i=j)))

theorem parent_lt (v : Fin 10) (hv : v≠0) : parent v < v := by
  fin_cases v <;> first | contradiction | decide

theorem tree_connected : T.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0,?_⟩
  intro v
  induction v using WellFounded.induction (measure (fun v : Fin 10 => v.val)).wf with
  | h v ih =>
    by_cases hv : v=0
    · subst v
      exact SimpleGraph.Reachable.refl _
    · have h := parent_lt v hv
      have ha : T.Adj (parent v) v := ⟨ne_of_lt h,Or.inl rfl⟩
      exact (ih _ h).trans ha.reachable

def explicitEdges : Finset (Sym2 (Fin 10)) :=
  {s(0,1),s(0,2),s(2,3),s(2,4),s(4,5),s(3,6),s(3,7),s(7,8),s(6,9)}

theorem edge_finset : T.edgeFinset=explicitEdges := by
  ext e
  obtain ⟨⟨i,j⟩,rfl⟩ := Sym2.mk_surjective e
  rw [SimpleGraph.mem_edgeFinset]
  fin_cases i <;> fin_cases j <;> decide

theorem tree_isTree : T.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨tree_connected, ?_⟩
  rw [Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card,edge_finset,Nat.card_eq_fintype_card,Fintype.card_fin]
  decide

abbrev Dart := {e : Fin 10 × Fin 10 // T.Adj e.1 e.2}

def reverse (e : Dart) : Dart := ⟨(e.val.2,e.val.1),e.property.symm⟩

def up (i : Fin 9) : Dart :=
  ⟨(parent i.succ,i.succ),ne_of_lt (parent_lt _ (Fin.succ_ne_zero _)),Or.inl rfl⟩

theorem up_lt (i : Fin 9) : (up i).val.1 < (up i).val.2 := parent_lt _ (Fin.succ_ne_zero _)

theorem up_bijective : Function.Bijective (fun i : Fin 9 =>
    (⟨up i,up_lt i⟩ : {e : Dart // e.val.1 < e.val.2})) := by
  constructor
  · intro i j h
    exact Fin.succ_injective _ (congrArg (fun e : {e : Dart // e.val.1 < e.val.2} => e.val.val.2) h)
  · rintro ⟨⟨⟨a,b⟩,ha⟩,h⟩
    change a<b at h
    change a≠b ∧ (parent b=a ∨ parent a=b) at ha
    have hb : b≠0 := by omega
    have hp : parent b=a := by
      rcases ha.2 with h'|h'
      · exact h'
      · have ha0 : a≠0 := by
          intro haz
          subst a
          have hpz : parent 0=0 := rfl
          omega
        have hh := parent_lt a ha0
        omega
    refine ⟨b.pred hb,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    have hbs : (b.pred hb).succ=b := Fin.succ_pred _ _
    simp [up,hbs,hp]

end GraphAmplitude
