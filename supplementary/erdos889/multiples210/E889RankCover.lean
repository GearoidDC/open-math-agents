import E889RankReduction

/-! A rank certificate that isolates the missing prime across a list of
bases also works for every smaller support contained in that list. -/
namespace Erdos889.RankCover
open RankSieve

structure Group where
  bases : List ℕ
  certs : List Certificate

def groupOK (p bound : ℕ) (g : Group) : Bool :=
  g.certs.all (valid p g.bases.toFinset) && decide (bound < forced g.certs)

private theorem valid_mono {p : ℕ} {S T : Finset ℕ} (sub : S⊆T)
    {c : Certificate} (good : valid p T c = true) : valid p S c = true := by
  obtain ⟨one,rows⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨pr,unit⟩ := of_decide_eq_true one
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true ⟨pr,fun b hb => unit b (sub hb)⟩,List.all_eq_true.mpr ?_⟩
  intro r hr
  obtain ⟨pq,lt,ret,ntr,logs⟩ := of_decide_eq_true (List.all_eq_true.mp rows r hr)
  exact decide_eq_true ⟨pq,lt,ret,ntr,fun b hb => logs b (sub hb)⟩

def contains (p k : ℕ) (groups : Array Group) (ids : Array ℕ) : Bool :=
  match ids[k]? with
  | none => false
  | some j =>
    match groups[j]? with
    | none => false
    | some g => decide (insert p k.primeFactors ⊆ g.bases.toFinset)

def coverage (p : ℕ) (groups : Array Group) (ids : Array ℕ) : Bool :=
  (List.range p).all (fun k => k==0 || contains p k groups ids)

theorem certified {p bound : ℕ} {groups : Array Group} {ids : Array ℕ}
    (checked : ∀ g∈groups, groupOK p bound g = true)
    (cover : coverage p groups ids = true) :
    ∀ k : ℕ, 0<k → k<p → ∃ cs : List Certificate,
      cs.all (valid p (insert p k.primeFactors)) = true ∧ bound < forced cs := by
  intro k pos lt
  have ok := List.all_eq_true.mp cover k (List.mem_range.mpr lt)
  have mem : contains p k groups ids = true := by simpa [pos.ne'] using ok
  unfold contains at mem
  split at mem
  · contradiction
  · split at mem
    · contradiction
    next g hg =>
      obtain ⟨all,lb⟩ := Bool.and_eq_true_iff.mp (checked g (Array.mem_of_getElem? hg))
      refine ⟨g.certs,List.all_eq_true.mpr ?_,of_decide_eq_true lb⟩
      exact fun c hc => valid_mono (of_decide_eq_true mem) (List.all_eq_true.mp all c hc)

end Erdos889.RankCover
#print axioms Erdos889.RankCover.certified
