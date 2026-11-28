import E889HomogeneousDual
import E889RankOffset

/-! A single weight vector can serve every missing prime on which it takes
an invertible value. Only its normalization depends on that prime. -/
namespace Erdos889.UniformRank
open Finset LogBook HomogeneousDual

def static (book : Book) (lo bound : ℕ) (g : Group) : Bool :=
  decide (bound<g.modulus ∧ ∀ b∈g.bases.toFinset, Nat.ModEq g.modulus (coeff book g b) 0) &&
  g.weights.all (fun i => decide (i.1<book.size ∧ i.1.Prime ∧ i.1<lo ∧
    g.modulus∣i.2*(i.1-1) ∧ ∀ b∈g.bases.toFinset, ¬i.1∣b))

private def scale (v : ℕ) (i : ℕ × ℕ) : ℕ × ℕ := (i.1,v*i.2)

private theorem injective_scale {v : ℕ} (hv : 0<v) : Function.Injective (scale v) := by
  rintro ⟨q,w⟩ ⟨r,y⟩ eq
  obtain ⟨h,d⟩ := Prod.mk.inj eq
  exact Prod.ext h (Nat.eq_of_mul_eq_mul_left hv d)

noncomputable def normalized (g : Group) (p v : ℕ) : Group :=
  ⟨p::g.bases,(g.weights.toFinset.image (scale v)).toList,g.modulus⟩

private theorem coeff_normalized (book : Book) (g : Group) (p b v : ℕ) (hv : 0<v) :
    coeff book (normalized g p v) b = v*coeff book g b := by
  simp only [coeff, normalized, Finset.toList_toFinset,
    Finset.sum_image (fun _ _ _ _ eq => injective_scale hv eq),scale,mul_sum,Nat.mul_assoc]

theorem valid_normalized {book : Book} {lo bound p v : ℕ} {g : Group}
    (checked : static book lo bound g=true) (prime : p.Prime) (lower : lo≤p)
    (hv : 0<v) (value : Nat.ModEq g.modulus (v*coeff book g p) 1) :
    valid book p bound (normalized g p v)=true := by
  obtain ⟨one,rows⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨lb,zero⟩ := of_decide_eq_true one
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true ⟨lb,by simp [normalized],?_⟩,List.all_eq_true.mpr ?_⟩
  · intro b hb
    rw [coeff_normalized _ _ _ _ _ hv]
    by_cases h : b=p
    · subst b
      simpa [normalized] using value
    · rw [if_neg h]
      have old : b∈g.bases.toFinset := by simpa [normalized,h] using hb
      simpa [normalized] using (zero b old).mul_left v
  · intro item hi
    have im : item∈g.weights.toFinset.image (scale v) := by simpa [normalized] using hi
    obtain ⟨i,mem,rfl⟩ := Finset.mem_image.mp im
    obtain ⟨size,pr,less,dv,units⟩ := of_decide_eq_true
      (List.all_eq_true.mp rows _ (List.mem_toFinset.mp mem))
    refine decide_eq_true ⟨size,pr,less.trans_le lower,?_,?_⟩
    · simpa [normalized,scale,Nat.mul_assoc] using dv.trans (Nat.dvd_mul_left (i.2*(i.1-1)) v)
    · intro b hb
      have hb' : b=p ∨ b∈g.bases.toFinset := by simpa [normalized] using hb
      rcases hb' with rfl|old
      · have hne := (less.trans_le lower).ne
        intro d
        exact hne ((Nat.prime_dvd_prime_iff_eq pr prime).mp d)
      · exact units b old

end Erdos889.UniformRank
#print axioms Erdos889.UniformRank.valid_normalized
