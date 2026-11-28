import E889FastLeaf

/-! Verify the common coefficients once per leaf template and the
primorial once per refinement. The right-hand sides depend on the CRT digit. -/
namespace Erdos889.FastShard
open LogBook ResidueBranches TreeVerifier

abbrev Template := Leaf × List ℕ

def childOK (book : Book) (leaves : Array Template) (v : Node) (D R i : ℕ)
    (known : List ℕ) : Bool :=
  let T := R+D*i
  let h := residueHit v.q T
  match v.children[h]?.getD 0 with
  | .negSucc j =>
    if let some t := leaves[j]? then FastLeaf.runtime book (D*v.q) T v.q t.1 t.2 else false
  | .ofNat 0 => autoOK (D*v.q) T h (v.autoPrime[h]?.getD 0) v.q
  | .ofNat (_+1) => decide (T ∈ known)

def nodeOK (book : Book) (leaves : Array Template) (v : Node) (D R : ℕ)
    (known : List ℕ) : Bool :=
  decide (R<D ∧ 0<v.q ∧ primorial v.q∣D*v.q) &&
  leaves.all (fun t => FastLeaf.setup book t.1 t.2) &&
  (List.range v.q).all (fun i => childOK book leaves v D R i known)

theorem node_sound {book : Book} (trusted : Trusted book) (leaves : Array Template) (v : Node)
    {D R : ℕ} {known : List ℕ} (proved : ∀ T ∈ known, EmptyClass (D*v.q) T)
    (pass : nodeOK book leaves v D R known = true) : EmptyClass D R := by
  unfold nodeOK at pass
  simp only [Bool.and_eq_true] at pass
  obtain ⟨⟨bounds,ready⟩,checked⟩ := pass
  obtain ⟨lt,pos,prior⟩ := of_decide_eq_true bounds
  apply refine_class lt pos
  intro i
  have here := List.all_eq_true.mp checked i.val (List.mem_range.mpr i.isLt)
  unfold childOK at here
  dsimp only at here
  intro n big sol res
  split at here
  · split at here
    next t eq =>
      have st := Array.all_eq_true_iff_forall_mem.mp ready t (Array.mem_of_getElem? eq)
      exact leaf_sound trusted _ (FastLeaf.implies_original prior st here) big sol res
    next => contradiction
  · exact automatic here big sol res
  · exact proved _ (of_decide_eq_true here) big sol res

end Erdos889.FastShard
#print axioms Erdos889.FastShard.node_sound
