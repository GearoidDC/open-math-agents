import E889UpperPeriodicPageInterpretation
import E889PrimorialCertificate
import E889HighPanelNormalization
import Mathlib.Data.Nat.Prime.Factorial

/-! Sparse ordinary order-five keys, computed from the nineteen packed
planes of one page. The factorial gcd identifies its exact prime bases. -/
namespace Erdos889.UpperPeriodic.PrimeKeys
open HighPanel OrderFivePage

def bases (start len : ℕ) := ((List.range len).map (start+·)).filter fun b =>
  b.gcd (Nat.factorial 672) == 1

theorem mem_bases {start len b : ℕ} (low : 672<start) (high : start+len≤451794) :
    b∈bases start len ↔ start≤b ∧ b<start+len ∧ b.Prime := by
  simp only [bases,List.mem_filter,List.mem_map,List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,coprime⟩
    exact ⟨by omega,by omega,PrimorialCertificate.small_factor_test (by omega)
      (t:=672) (by omega) coprime⟩
  · rintro ⟨lo,hi,pr⟩
    exact ⟨⟨b-start,by omega,by omega⟩,pr.coprime_factorial_of_lt (by omega)⟩

def normalized (entries : List ℕ) :=
  let pivot := (entries.find? (· != 0)).getD 0
  let inv := ((List.range 5).find? (fun a => a*pivot%5 == 1)).getD 0
  entries.foldr (fun a n => a*inv%5+5*n) 0

def key (b : ℕ) := normalized ((List.range 19).map (fun j => scalarDot j b % 5))

def pageKey (data : ℕ → ℕ) (i : ℕ) :=
  normalized ((List.range 19).map (fun j => digit 16 (data j) i % 5))

theorem page_key {start len : ℕ} (data : ℕ → ℕ)
    (planes : ∀ j : Fin 19, data j.val=plane start len j.val) (i : Fin len) :
    pageKey data i.val = key (start+i.val) := by
  unfold pageKey key
  apply congrArg normalized
  apply List.map_congr_left
  intro j mem
  let j' : Fin 19 := ⟨j,List.mem_range.mp mem⟩
  rw [planes j',plane_scalar _ _ j' i]

private def emptyTape : Tape := ⟨0,#[]⟩
def geometry : Panel := ⟨5,16,16,19,23087,rows,emptyTape,emptyTape,emptyTape,
  emptyTape,emptyTape,0⟩

private theorem layout : FitsLayout geometry := by
  have ok : rows.toList.all (fun r => decide (r.weights<(2^16)^19)) = true := by decide +kernel
  intro r mem
  exact (reconstruct_word 16 19 r.weights (of_decide_eq_true
    (List.all_eq_true.mp ok r (Array.mem_toList_iff.mpr mem)))).symm

private theorem dot (b j : ℕ) : naturalDot geometry b j = scalarDot j b := by
  unfold naturalDot scalarDot logAt weight
  simp only [geometry,Nat.mul_comm]

theorem key_eq_code (b : ℕ) : key b = code geometry (HighPanel.projected geometry b) := by
  have lanes (j : Fin 19) : digit 16 (HighPanel.projected geometry b) j.val = scalarDot j.val b :=
    (projected_lane geometry layout b j.val (fun k h => (dot b k) ▸ scalar_bound ⟨k,h⟩ b) j.isLt).trans (dot b j.val)
  change normalized _ = normalized ((List.range 19).map (fun j => digit 16 (HighPanel.projected geometry b) j%5))
  apply congrArg normalized
  apply List.map_congr_left
  intro j hj
  rw [lanes ⟨j,List.mem_range.mp hj⟩]

abbrev Entry := ℕ × ℕ

def rowOK (data : ℕ → ℕ) (start len : ℕ) (e : Entry) := decide
  (start≤e.1 ∧ e.1<start+len ∧ pageKey data (e.1-start)=e.2 ∧ e.2≠0)

theorem from_rows {data : ℕ → ℕ} {start len : ℕ} {entries : List Entry}
    (planes : ∀ j : Fin 19, data j.val=plane start len j.val)
    (all : entries.all (rowOK data start len) = true) (e : Entry) (mem : e∈entries) :
    key e.1=e.2 ∧ e.2≠0 := by
  obtain ⟨lo,hi,val,nz⟩ := of_decide_eq_true (List.all_eq_true.mp all e mem)
  have delta := page_key data planes (⟨e.1-start,by omega⟩ : Fin len)
  rw [Nat.add_sub_of_le lo] at delta
  exact ⟨delta.symm.trans val,nz⟩

theorem key_nonzero {start len b : ℕ} {entries : List Entry} (low : 672<start)
    (high : start+len≤451794) (cover : entries.map Prod.fst=bases start len)
    (keys : ∀ e∈entries, key e.1=e.2 ∧ e.2≠0)
    (lo : start≤b) (hi : b<start+len) (pr : b.Prime) :
    key b≠0 := by
  have mem := (mem_bases low high).mpr ⟨lo,hi,pr⟩
  rw [←cover,List.mem_map] at mem
  obtain ⟨e,he,rfl⟩ := mem
  exact (keys e he).1 ▸ (keys e he).2

end Erdos889.UpperPeriodic.PrimeKeys
#print axioms Erdos889.UpperPeriodic.PrimeKeys.key_eq_code
#print axioms Erdos889.UpperPeriodic.PrimeKeys.from_rows
