import OMAReductions.R_arxiv_1812_05930_R1_H3_R1

-- Credit: @GearoidDC with Codex. Counter extraction and TM2 construction.
-- Graph definitions and endpoint characterization by @ryansolves.
-- Private-edge method after @chillout222.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-38547.lean (via LTS Wiki)
/- Private split of the R1.H3 solution, GearoidDC / Codex.
   Graph codec adapted from mo-38547 (Apache-2.0), @Aryan-Poonacha,
   @mattdorman and PolyTimeLib contributors. Parallel H3Test infrastructure
   and IMCounter by GearoidDC / Codex. Registration by @ryansolves. -/
namespace H3Bits
def polySqrt (inp : List Bool) : ℕ :=
  ((List.range inp.length).flatMap fun k =>
    if decide ((k + 1) * (k + 1) ≤ inp.length) then [true] else []).length

def vertsUpTo (inp : List Bool) (m : ℕ) : List ℕ :=
  (List.range inp.length).flatMap fun k => if decide (k + 1 ≤ m) then [k] else []
end H3Bits
/- Private H3 feasibility test. Credit @GearoidDC. The raw-input dimension
   and vertex range routines are from the attributed mo-38547 extract. -/
namespace H3Test
open H3Bits
abbrev Bits := List Bool
abbrev Arc := ℕ × ℕ
abbrev Chosen := List Arc

def vertices (x : Bits) : List ℕ := vertsUpTo x (polySqrt x)

def pairs (x : Bits) : List Arc :=
  (vertices x).flatMap fun i => (vertices x).map fun j => (i,j)

def entry (x : Bits) (i j : ℕ) : Bool :=
  x[i * polySqrt x + j]?.getD false

def clash (x : Bits) (p q : Arc) : Bool :=
  entry x p.1 q.1 || entry x p.1 q.2 || entry x p.2 q.1 || entry x p.2 q.2

def scan (x : Bits) (s : Chosen) (p : Arc) : Chosen :=
  if entry x p.1 p.2 && !(s.any (clash x p)) then p :: s else s

def chosen (x : Bits) : Chosen := (pairs x).foldl (scan x) []

def same (p q : Arc) : Bool :=
  (decide (p.1 = q.1) && decide (p.2 = q.2)) ||
    (decide (p.1 = q.2) && decide (p.2 = q.1))

def solve (x : Bits) : Bits :=
  (pairs x).map fun p => (chosen x).any (same p)

end H3Test

namespace H3Test
def ticks : ℕ → Bits → Bits
  | 0, _ => [false]
  | d+1, x => (false :: x).flatMap fun _ => ticks d x

end H3Test
namespace IMCounter
open Finset
variable {ι α : Type} (S : Finset ι) (a b : ι → α → ℕ)

def score (S : Finset ι) (f : ι → α → ℕ) (d : ι → ℕ) (c : α) : ℕ :=
  ∑ i ∈ S, d i * f i c

def pick (d : ι → ℕ) : List α → Option α
  | [] => none
  | c :: cs => if score S a d c ≤ score S b d c then some c else pick d cs

def total (f : ι → α → ℕ) (l : List α) (i : ι) := (l.map (f i)).sum

end IMCounter
namespace IMCounter
variable {ι α : Type} (S : Finset ι) (a b : ι → α → ℕ) (cs : List α)

def debt (l : List α) (i : ι) := total a l i - total b l i

def extend (l : List α) :=
  match pick S a b (debt a b l) cs with
  | none => l
  | some c => c :: l

def history (fuel : List Bool) :=
  fuel.foldl (fun l _ => extend S a b cs l) []

end IMCounter
namespace Extract
open H3Test H3Bits IMCounter Finset
variable {Y : Type}

-- Trial
def top (d : Y) (l : List Y) (w : Y → ℕ) : Y :=
  ((l.filter fun c => !(l.any fun k => decide (w c + 1 ≤ w k)))[0]?).getD d


-- Trial
def menu (x : Bits) := (pairs x).filter fun a => entry x a.1 a.2
def touch (a c : Arc) : Bool :=
  ((decide (a.1 = c.1) || decide (a.1 = c.2)) ||
    (decide (a.2 = c.1) || decide (a.2 = c.2)))
def block (q : ℕ) (a c : Arc) := if touch a c then q else 0
def unitRow (_ _ : Arc) := 1
def trial (x : Bits) (q : ℕ) :=
  history (menu x).toFinset (block q) unitRow (menu x) (ticks 5 x)
def goodQ (x : Bits) (q : ℕ) := decide ((trial x q).length = (ticks 5 x).length)
def choices (x : Bits) := (List.range x.length).map (fun i => i+1)
def quota (x : Bits) := top 0 ((choices x).filter (goodQ x)) id
def sample (x : Bits) := trial x (quota x)
def denom (x : Bits) := (x.length+1)^5+(x.length+1)^4


-- Trial
def matrix (x : Bits) (l : Chosen) := (pairs x).map fun p => l.any (same p)

-- Moves
def avail (x : Bits) (U l : Chosen) :=
  U.filter fun p => !(l.any (clash x p))
def dropEdge (l : Chosen) (e : Arc) := l.filter fun f => !(same e f)
def adds (x : Bits) (U l : Chosen) :=
  (avail x U l).map fun f => f :: l
def replaceAt (x : Bits) (U l : Chosen) (c : Arc → ℕ) (e : Arc) : List Chosen :=
  let t := dropEdge l e
  (avail x U t).flatMap fun f =>
    adds x U (f::t) ++ (if decide (c f + 1 ≤ c e) then [f::t] else [])
def options (x : Bits) (U l : Chosen) (c : Arc → ℕ) :=
  adds x U l ++ l.flatMap (replaceAt x U l c)
def move (x : Bits) (U : Chosen) (c : Arc → ℕ) (l : Chosen) :=
  (options x U l c)[0]?.getD l
def search (x : Bits) (U : Chosen) (c : Arc → ℕ) :=
  (ticks 3 x).foldl (fun s _ => move x U c s) ([] : Chosen)


-- Output
def greedy (x : Bits) (l : Chosen) := l.foldl (scan x) []
def front (x : Bits) (l : Chosen) := (pairs x).filter (fun p => l.any (same p))
def finish (x : Bits) (l : Chosen) := greedy x (front x l ++ pairs x)
def select (x : Bits) (pool : List Chosen) :=
  top [] (([]::pool).map (finish x)) List.length
def emitPool (x : Bits) (pool : List Chosen) := matrix x (select x pool)


-- Vector
def mass (x : Bits) (p : Arc) : ℕ :=
  ((sample x).map fun a => if same p a then quota x else 0).sum


-- Prices
abbrev Row := (Arc × Arc) × (ℕ × Arc)
abbrev Request := (Bits × ℕ) × List Row

def indices (z : Request) := List.range z.2.length
def atom (z : Request) (i : ℕ) := z.2[i]?.getD (show Row from (((0,0),(0,0)),(0,0,0)))
def amount (r : Row) (v : ℕ) :=
  (if decide (r.1.1.1 = v) then r.1.2.1 else 0) + (if decide (r.1.1.2 = v) then r.1.2.2 else 0)
def target (z : Request) (i _ : ℕ) := (atom z i).2.1
def offer (z : Request) (i v : ℕ) := z.1.2 * amount (atom z i) v
-- The degenerate clock costs one tick. Pattern matching on the input
-- keeps Lean from expanding a thirtieth power on an unknown tape.
def timeList (z : Request) :=
  match z.1.1 with
  | [] => [false]
  | b::t => ticks 30 (b::t)

lemma timeEq (z : Request) : timeList z = ticks 30 z.1.1 := by
  have empty (d : ℕ) : ticks d [] = [false] := by
    induction d with
    | zero => rfl
    | succ d ih => rw [ticks]; simp only [List.flatMap_cons,ih,List.flatMap_nil,List.append_nil]
  unfold timeList
  cases z.1.1 with
  | nil => exact (empty 30).symm
  | cons => rfl
def bids (z : Request) :=
  history (indices z).toFinset (target z) (offer z) (vertices z.1.1) (timeList z)
def rejects (z : Request) := decide ((bids z).length + 1 ≤ (timeList z).length)
def debts (z : Request) := debt (target z) (offer z) (bids z)
def frequency (l : List ℕ) (i : ℕ) := (l.map fun j => if decide (i = j) then 1 else 0).sum
def num (z : Request) (i : ℕ) :=
  (z.1.1.length + 1) * z.1.2 * frequency (bids z) i + (timeList z).length
def den (z : Request) := (z.1.1.length+1) * (timeList z).length
def firstReject (l : List Request) := (l.filter rejects)[0]?.getD (([],0),[])
def fails (l : List Request) := l.any rejects


-- Table
abbrev VList := List ℕ
abbrev Frozen := Bits × VList
abbrev Ask := (Frozen × VList) × ℕ
def has (l : VList) (i : ℕ) := l.any fun a => decide (i = a)
def induced (x : Bits) (A : VList) :=
  (menu x).filter fun e => has A e.1 && has A e.2
def rawStar (s : Frozen) (i : ℕ) :=
  (s.2.map fun j => if entry s.1 i j then mass s.1 (i,j) else 0).sum
def makeRows (P h l : ℕ) (e : Arc) : List Row :=
  if decide (l ≤ h) then
    [((e,(8*P,12*P)),(10*P,8*P,0)), ((e,(12*P,8*P)),(10*P,8*P,0))] ++
    (if decide (1003*P+1 ≤ 1000*(h+l)) then
      [((e,(8*P,8*P)),(10*P,8*P,0)), ((e,(0,8*P)),(5*P,0,8*P))]
     else if decide (P+1 ≤ h+l) && decide (100*h ≤ 53*P) then
      [((e,(20*(P-h),20*(P-l))),(10*P,8*P,0))] else [])
  else []
def ask (s : Frozen) (J : VList) (B : ℕ) : Request :=
  ((s.1,B),(induced s.1 J).flatMap fun e =>
    makeRows (denom s.1) (rawStar s e.1) (rawStar s e.2) e)

def feePart (x : Bits) (e : Arc) (r : Row) :=
  (if clash x r.1.1 e then r.2.2.1 else 0) +
  ((if entry x r.1.1.2 e.1 then 1 else 0) +
   (if entry x r.1.1.2 e.2 then 1 else 0)) * r.2.2.2
def rawFee (z : Request) (e : Arc) :=
  ((indices z).map fun i => debts z i * feePart z.1.1 e (atom z i)).sum


-- Table
def improve (z : Request) (J : VList) :=
  search z.1.1 (induced z.1.1 J) (rawFee z)


-- Peeling
def near (x : Bits) (i : ℕ) (e : Arc) := entry x i e.1 || entry x i e.2
def alive (x : Bits) (V : VList) (l : Chosen) :=
  V.filter fun i => !(l.any (near x i))
def takeEdge (x : Bits) (l : Chosen) (e : Arc) :=
  let s := (x,alive x (vertices x) l)
  !(l.any (clash x e)) && decide (11*denom x + 1 ≤ 8*(rawStar s e.1 + rawStar s e.2))
def peelStep (x : Bits) (l : Chosen) (e : Arc) := if takeEdge x l e then e :: l else l
def peeled (x : Bits) := (menu x).foldl (peelStep x) []
def freeze (x : Bits) : Frozen := (x,alive x (vertices x) (peeled x))
def highs (s : Frozen) (v : VList) := v.filter fun i =>
  decide (50075*denom s.1+1 ≤ 100000 * rawStar s i)
def highPairs (s : Frozen) :=
  (induced s.1 (highs s s.2)).foldl (scan s.1) []
def residual (s : Frozen) :=
  s.2.filter fun i =>
    !(has (highs s s.2) i && (highPairs s).any (near s.1 i))


-- Private
def seesSome (x : Bits) (R : VList) (j : ℕ) := R.any fun i => entry x i j
def minus (R : VList) (i : ℕ) := R.filter fun k => !(decide (k = i))
def uncovered (x : Bits) (U R : VList) := U.filter fun j => !(seesSome x R j)
def shrink (x : Bits) (U R : VList) (i : ℕ) :=
  if decide ((uncovered x U (minus R i)).length = 0) then minus R i else R
def centers (x : Bits) (U H : VList) := H.foldl (shrink x U) H
def privatePairs (x : Bits) (U H : VList) : Chosen :=
  let R := centers x U H
  R.map fun i => (i,(uncovered x U (minus R i))[0]?.getD 0)


-- Prefixes
def trials (x : Bits) := List.range (x.length + 1)
def extremeArc (s : Frozen) (e : Arc) :=
  decide (82*denom s.1 ≤ 100*rawStar s e.1) &&
  decide (475*denom s.1 ≤ 1000*rawStar s e.2)
def extremeList (s : Frozen) :=
  ((induced s.1 (residual s)).filter (extremeArc s)).foldl (scan s.1) []
def cheaper (s : Frozen) (z : Request) (v : ℕ) :=
  (residual s).filter fun j =>
    decide (num z j ≤ num z v) && seesSome s.1 (highs s (residual s)) j
def cutList (s : Frozen) (z : Request) (v : ℕ) :=
  privatePairs s.1 (cheaper s z v) (highs s (residual s))
def initialPrice (s : Frozen) (b : ℕ) := ask s (residual s) b
def prefixes (s : Frozen) : List Chosen :=
  [] :: extremeList s :: ((trials s.1).flatMap fun b =>
    (vertices s.1).map (cutList s (initialPrice s b)))


-- Bins
def tall (s : Frozen) (J : VList) (k : ℕ) :=
  J.filter fun i => decide (2006*denom s.1+1 ≤ 2000*rawStar s i + 3*(k+1)*denom s.1)
def band (s : Frozen) (k j : ℕ) :=
  decide (3*k*denom s.1+1 ≤ 2000*rawStar s j) &&
    decide (2000*rawStar s j ≤ 3*(k+1)*denom s.1)
def binLows (s : Frozen) (J : VList) (m : Chosen) (k : ℕ) :=
  (alive s.1 J m).filter fun j => band s k j && seesSome s.1 (tall s J k) j
def binMatch (s : Frozen) (J : VList) (m : Chosen) (k : ℕ) :=
  privatePairs s.1 (binLows s J m k) (tall s J k)
def recovery (s : Frozen) (J : VList) (z : Request) : List Chosen :=
  let m := improve z J
  m :: (List.range 334).map (binMatch s J m)


-- Machine
def failed (s : Frozen) (J : VList) :=
  ((trials s.1).map (ask s J)).filter rejects

def plans (s : Frozen) (R : Chosen) :=
  let J := alive s.1 (residual s) R
  R :: ((failed s J).flatMap (recovery s J)).map (fun m => R ++ m)

def pool (x : Bits) : List Chosen :=
  let s := freeze x
  (highPairs s :: (prefixes s).flatMap (plans s)).map fun l => peeled x ++ l

def algorithm (x : Bits) := emitPool x (pool x)


open OMA.S_arxiv_1812_05930
end Extract
/- Private split of the R1.H3 solution, GearoidDC / Codex.
   Graph codec adapted from mo-38547 (Apache-2.0), @Aryan-Poonacha,
   @mattdorman and PolyTimeLib contributors. Parallel H3Test infrastructure
   and IMCounter by GearoidDC / Codex. Registration by @ryansolves. -/
/- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-38547.lean (via LTS Wiki)
Git blob 5e9e03124b2a79be7ba261a363662504c9359761, lines 681–5864, 6371–6376,
6405–6445 and 6567–6632, 6659–6662. Credit @Aryan-Poonacha and @mattdorman,
and the PolyTimeLib contributors. Extracted for private replay, with
the graph helpers exposed in the H3Bits namespace. Apache-2.0. -/
namespace LocalBitstring

open Computability Turing

class BitstringEncoding (α : Type*) extends Computability.Encoding α Bool

namespace BitstringEncoding

variable {α β : Type*}

def bitEncode [BitstringEncoding α] (a : α) : List Bool := toEncoding.encode a

def bitDecode [BitstringEncoding α] (l : List Bool) : Option α := toEncoding.decode l

@[simp]
theorem bitDecode_bitEncode [BitstringEncoding α] (a : α) : bitDecode (bitEncode a) = some a :=
  toEncoding.decode_encode a

instance : BitstringEncoding ℕ where
  encode := Computability.encodeNat
  decode l := some (Computability.decodeNat l)
  decode_encode n := congrArg some (Computability.decode_encodeNat n)

instance : BitstringEncoding Bool where
  encode b := [b]
  decode l := match l with
    | [b] => some b
    | _ => none
  decode_encode _ := rfl

def delimit : List Bool → List Bool
  | [] => [false]
  | b :: l => true :: b :: delimit l

def undelimit : List Bool → Option (List Bool × List Bool)
  | false :: rest => some ([], rest)
  | true :: b :: input => (undelimit input).map fun p => (b :: p.1, p.2)
  | _ => none

@[simp]
theorem undelimit_delimit (l rest : List Bool) :
    undelimit (delimit l ++ rest) = some (l, rest) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, undelimit, ih]

@[simp]
theorem length_delimit (l : List Bool) : (delimit l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [delimit, ih]; omega

def undelimitBlocksAux : ℕ → List Bool → Option (List (List Bool))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, input =>
    (undelimit input).bind fun p => (undelimitBlocksAux fuel p.2).map (p.1 :: ·)

def undelimitBlocks (input : List Bool) : Option (List (List Bool)) :=
  undelimitBlocksAux input.length input

theorem length_le_length_flatten_delimit (l : List (List Bool)) :
    l.length ≤ ((l.map delimit).flatten).length := by
  induction l with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      length_delimit]
    omega

private theorem undelimitBlocksAux_flatten_delimit (l : List (List Bool)) (fuel : ℕ)
    (hfuel : l.length ≤ fuel) : undelimitBlocksAux fuel ((l.map delimit).flatten) = some l := by
  induction l generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons b t ih =>
    rw [List.length_cons] at hfuel
    cases fuel <;> cases b <;> grind [delimit, undelimitBlocksAux, undelimit_delimit]

theorem undelimitBlocks_flatten_delimit (l : List (List Bool)) :
    undelimitBlocks ((l.map delimit).flatten) = some l :=
  undelimitBlocksAux_flatten_delimit l _ (length_le_length_flatten_delimit l)

@[simp]
theorem mapM_bitDecode_map_bitEncode [BitstringEncoding α] (l : List α) :
    (l.map bitEncode).mapM bitDecode = some l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

instance [BitstringEncoding α] [BitstringEncoding β] : BitstringEncoding (α × β) where
  encode p := delimit (bitEncode p.1) ++ bitEncode p.2
  decode input :=
    match undelimit input with
    | none => none
    | some (block, rest) =>
      match bitDecode block, bitDecode rest with
      | some a, some b => some (a, b)
      | _, _ => none
  decode_encode p := by simp

instance [BitstringEncoding α] : BitstringEncoding (List α) where
  encode l := ((l.map bitEncode).map delimit).flatten
  decode input := (undelimitBlocks input).bind (·.mapM bitDecode)
  decode_encode l := by
    rw [undelimitBlocks_flatten_delimit (l.map bitEncode)]
    exact mapM_bitDecode_map_bitEncode l

end BitstringEncoding

namespace ComplexityTheory

def IsPolyTimeWithEncoding {α β Γα Γβ : Type} (ea : Encoding α Γα) (eb : Encoding β Γβ)
    (f : α → β) : Prop :=
  Nonempty (TM2ComputableInPolyTime ea.encode eb.encode f)

def IsPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (f : α → β) : Prop :=
  IsPolyTimeWithEncoding (BitstringEncoding.toEncoding (α := α)) (BitstringEncoding.toEncoding (α := β)) f

theorem isPolyTime_id {α : Type} [BitstringEncoding α] : IsPolyTime (id : α → α) :=
  ⟨Turing.idComputableInPolyTime BitstringEncoding.bitEncode⟩

end ComplexityTheory

end LocalBitstring

namespace PolyTimeLib

open LocalBitstring LocalBitstring.BitstringEncoding LocalBitstring.ComplexityTheory
open Computability Turing StateTransition BigOperators

local instance instKFin (M : FinTM2) : Fintype M.K := M.kFin
local instance instΛFin (M : FinTM2) : Fintype M.Λ := M.ΛFin
local instance instσFin (M : FinTM2) : Fintype M.σ := M.σFin
local instance instΓk₀Fin (M : FinTM2) : Fintype (M.Γ M.k₀) := M.Γk₀Fin

private lemma iterate_bind_none {σ : Type*} (step : σ → Option σ) (t : ℕ) :
    (flip bind step)^[t] none = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih

private lemma zz01 {σ : Type*} (step : σ → Option σ) (x : σ) :
    flip bind step (some x) = step x := rfl

private def stmtPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtPushes q
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0

private lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self, List.length_cons] at h1
      omega
    · simp only [Function.update_of_ne hk] at h1
      omega
  | peek k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | pop k' f q ih =>
    simp only [TM2.stepAux, stmtPushes]
    have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self] at h1
      have htail : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
      omega
    · simp only [Function.update_of_ne hk] at h1
      exact h1
  | load a q ih =>
    simp only [TM2.stepAux, stmtPushes]
    exact ih _ S
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, stmtPushes]
    cases p v
    · simp only [Bool.cond_false]
      have h2 := ih₂ v S
      omega
    · simp only [Bool.cond_true]
      have h1 := ih₁ v S
      omega
  | goto _ =>
    simp [stmtPushes]
  | halt =>
    simp [stmtPushes]

private def maxPushes (tm : FinTM2) : ℕ :=
  Finset.univ.sup fun l : tm.Λ => stmtPushes (tm.m l)

private lemma evals_stk_length_le (tm : FinTM2) (s : ℕ) (c c' : tm.Cfg)
    (heval : (flip bind tm.step)^[s] (some c) = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + s * maxPushes tm := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq, zero_mul, add_zero] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, zz01] at heval
    rcases c with ⟨l_opt, v, S⟩
    rcases l_opt with _ | l
    · change (flip bind tm.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval
      cases heval
    · change (flip bind tm.step)^[s] (some (TM2.stepAux (tm.m l) v S)) = some c' at heval
      have hrec := ih (TM2.stepAux (tm.m l) v S) heval
      have hstep := stepAux_stk_length_le (tm.m l) v S k
      have hle : stmtPushes (tm.m l) ≤ maxPushes tm :=
        Finset.le_sup (f := fun l : tm.Λ => stmtPushes (tm.m l)) (Finset.mem_univ l)
      dsimp only
      rw [Nat.succ_mul]
      omega

private lemma initList_stk_length_le (tm : FinTM2) (L : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm L).stk k).length ≤ L.length := by
  by_cases hk : k = tm.k₀
  · subst hk
    simp [initList]
  · simp [initList, hk]

private lemma haltList_stk_k1 (tm : FinTM2) (L : List (tm.Γ tm.k₁)) :
    (haltList tm L).stk tm.k₁ = L := by
  simp [haltList]

private lemma poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

private def delimitRevAux : List Bool → List Bool → List Bool
  | [], acc => acc
  | b :: rest, acc => delimitRevAux rest (true :: b :: acc)

private lemma delimitRevAux_append (xs ys acc : List Bool) :
    delimitRevAux (xs ++ ys) acc = delimitRevAux ys (delimitRevAux xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih => exact ih (true :: b :: acc)

private lemma delimitRevAux_reverse (L acc : List Bool) :
    delimitRevAux L.reverse (false :: acc) = delimit L ++ acc := by
  induction L with
  | nil => rfl
  | cons b l ih =>
    simp only [List.reverse_cons, delimitRevAux_append, ih, delimitRevAux, delimit,
      List.cons_append]

private structure CompData where
  tmF : FinTM2
  tmG : FinTM2
  outF : tmF.Γ tmF.k₁ ≃ Bool
  inG : tmG.Γ tmG.k₀ ≃ Bool

private abbrev CompData.CK (C : CompData) : Type := Unit ⊕ C.tmF.K ⊕ C.tmG.K
private abbrev CompData.CΛ (C : CompData) : Type := Fin 2 ⊕ C.tmF.Λ ⊕ C.tmG.Λ
private abbrev CompData.Cσ (C : CompData) : Type := Option Bool × C.tmF.σ × C.tmG.σ

private abbrev CompData.cΓ (C : CompData) : C.CK → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl kf) => C.tmF.Γ kf
  | Sum.inr (Sum.inr kg) => C.tmG.Γ kg

private def CompData.liftF (C : CompData) (next : C.CΛ) :
    TM2.Stmt C.tmF.Γ C.tmF.Λ C.tmF.σ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (C.liftF next q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftF next q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftF next q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (C.liftF next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.1) (C.liftF next q₁) (C.liftF next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inl (l v.2.1)))
  | .halt => .goto (fun _ => next)

private def CompData.liftG (C : CompData) :
    TM2.Stmt C.tmG.Γ C.tmG.Λ C.tmG.σ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.2) (C.liftG q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftG q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftG q)
  | .load a q => .load (fun v => (v.1, v.2.1, a v.2.2)) (C.liftG q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.2) (C.liftG q₁) (C.liftG q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inr (l v.2.2)))
  | .halt => .halt

private def CompData.cStmt (C : CompData) : C.CΛ → TM2.Stmt C.cΓ C.CΛ C.Cσ
  | Sum.inl 0 =>
    .pop (Sum.inr (Sum.inl C.tmF.k₁)) (fun v o => (o.map C.outF.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl ()) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 0))))
        (.goto (fun _ => Sum.inl 1)))
  | Sum.inl 1 =>
    .pop (Sum.inl ()) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmG.k₀)) (fun v => C.inG.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr (Sum.inr C.tmG.main))))
  | Sum.inr (Sum.inl lf) => C.liftF (Sum.inl 0) (C.tmF.m lf)
  | Sum.inr (Sum.inr lg) => C.liftG (C.tmG.m lg)

private abbrev CompData.cTM (C : CompData) : FinTM2 where
  K := C.CK
  k₀ := Sum.inr (Sum.inl C.tmF.k₀)
  k₁ := Sum.inr (Sum.inr C.tmG.k₁)
  Γ := C.cΓ
  Λ := C.CΛ
  main := Sum.inr (Sum.inl C.tmF.main)
  σ := C.Cσ
  initialState := (none, C.tmF.initialState, C.tmG.initialState)
  Γk₀Fin := C.tmF.Γk₀Fin
  m := C.cStmt

private abbrev CompData.mkCfg (C : CompData) (l : Option C.CΛ) (v : C.Cσ)
    (S : ∀ k : C.CK, List (C.cΓ k)) : C.cTM.Cfg :=
  ⟨l, v, S⟩

private abbrev CompData.initVar (C : CompData) : C.Cσ :=
  (none, C.tmF.initialState, C.tmG.initialState)

@[simp]
private def CompData.mergeF (C : CompData)
    (Sf : ∀ kf, List (C.tmF.Γ kf)) : ∀ k : C.CK, List (C.cΓ k)
  | Sum.inr (Sum.inl kf) => Sf kf
  | _ => []

private def CompData.embedF (C : CompData) (next : C.CΛ) (v1 : Option Bool) (v3 : C.tmG.σ)
    (c : C.tmF.Cfg) : C.cTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some lf => some (Sum.inr (Sum.inl lf))
      | none => some next)
    (v1, c.var, v3)
    (C.mergeF c.stk)

private lemma comp_stepAux_liftF (C : CompData) (next : C.CΛ) (v1 : Option Bool) (v3 : C.tmG.σ)
    (q : TM2.Stmt C.tmF.Γ C.tmF.Λ C.tmF.σ) (vf : C.tmF.σ) (Sf : ∀ kf, List (C.tmF.Γ kf)) :
    TM2.stepAux (C.liftF next q) (v1, vf, v3) (C.mergeF Sf) =
      C.embedF next v1 v3 (TM2.stepAux q vf Sf) := by
  induction q generalizing vf Sf with
  | push kf f q ih =>
    simp only [CompData.liftF, TM2.stepAux]
    have hupd : Function.update (C.mergeF Sf) (Sum.inr (Sum.inl kf))
        (f vf :: C.mergeF Sf (Sum.inr (Sum.inl kf))) =
        C.mergeF (Function.update Sf kf (f vf :: Sf kf)) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih vf _
  | peek _ _ _ ih => simp only [CompData.liftF, TM2.stepAux, CompData.mergeF]; exact ih _ Sf
  | pop kf f q ih =>
    simp only [CompData.liftF, TM2.stepAux]
    have hupd : Function.update (C.mergeF Sf) (Sum.inr (Sum.inl kf))
        (C.mergeF Sf (Sum.inr (Sum.inl kf))).tail =
        C.mergeF (Function.update Sf kf (Sf kf).tail) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [CompData.liftF, TM2.stepAux]; exact ih _ Sf
  | branch p _ _ ih₁ ih₂ =>
    simp only [CompData.liftF, TM2.stepAux]
    cases p vf
    · simp only [Bool.cond_false]; exact ih₂ vf Sf
    · simp only [Bool.cond_true]; exact ih₁ vf Sf
  | goto _ => rfl
  | halt => rfl

private lemma comp_sim_tmF (C : CompData) (v1 : Option Bool) (v3 : C.tmG.σ)
    (s : ℕ) (c c' : C.tmF.Cfg)
    (heval : (flip bind C.tmF.step)^[s] (some c) = some c') :
    (flip bind C.cTM.step)^[s] (some (C.embedF (Sum.inl 0) v1 v3 c)) =
      some (C.embedF (Sum.inl 0) v1 v3 c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, zz01] at heval ⊢
    rcases c with ⟨_ | lf, vf, Sf⟩
    · change (flip bind C.tmF.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmF.step)^[s] (some (TM2.stepAux (C.tmF.m lf) vf Sf)) = some c' at heval
      have hstep : C.cTM.step (C.embedF (Sum.inl 0) v1 v3 ⟨some lf, vf, Sf⟩) =
          some (C.embedF (Sum.inl 0) v1 v3 (TM2.stepAux (C.tmF.m lf) vf Sf)) :=
        congrArg some (comp_stepAux_liftF C (Sum.inl 0) v1 v3 (C.tmF.m lf) vf Sf)
      rw [hstep]; exact ih _ heval

@[simp]
private def CompData.mergeG (C : CompData)
    (Sg : ∀ kg, List (C.tmG.Γ kg)) : ∀ k : C.CK, List (C.cΓ k)
  | Sum.inr (Sum.inr kg) => Sg kg
  | _ => []

private def CompData.embedG (C : CompData) (v1 : Option Bool) (v2 : C.tmF.σ)
    (c : C.tmG.Cfg) : C.cTM.Cfg :=
  C.mkCfg (c.l.map fun lg => Sum.inr (Sum.inr lg)) (v1, v2, c.var) (C.mergeG c.stk)

private lemma comp_stepAux_liftG (C : CompData) (v1 : Option Bool) (v2 : C.tmF.σ)
    (q : TM2.Stmt C.tmG.Γ C.tmG.Λ C.tmG.σ) (vg : C.tmG.σ) (Sg : ∀ kg, List (C.tmG.Γ kg)) :
    TM2.stepAux (C.liftG q) (v1, v2, vg) (C.mergeG Sg) =
      C.embedG v1 v2 (TM2.stepAux q vg Sg) := by
  induction q generalizing vg Sg with
  | push kg f q ih =>
    simp only [CompData.liftG, TM2.stepAux]
    have hupd : Function.update (C.mergeG Sg) (Sum.inr (Sum.inr kg))
        (f vg :: C.mergeG Sg (Sum.inr (Sum.inr kg))) =
        C.mergeG (Function.update Sg kg (f vg :: Sg kg)) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = kg
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vg _
  | peek _ _ _ ih => simp only [CompData.liftG, TM2.stepAux, CompData.mergeG]; exact ih _ Sg
  | pop kg f q ih =>
    simp only [CompData.liftG, TM2.stepAux]
    have hupd : Function.update (C.mergeG Sg) (Sum.inr (Sum.inr kg))
        (C.mergeG Sg (Sum.inr (Sum.inr kg))).tail =
        C.mergeG (Function.update Sg kg (Sg kg).tail) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = kg
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [CompData.liftG, TM2.stepAux]; exact ih _ Sg
  | branch p _ _ ih₁ ih₂ =>
    simp only [CompData.liftG, TM2.stepAux]
    cases p vg
    · simp only [Bool.cond_false]; exact ih₂ vg Sg
    · simp only [Bool.cond_true]; exact ih₁ vg Sg
  | goto _ => rfl
  | halt => rfl

private lemma comp_sim_tmG (C : CompData) (v1 : Option Bool) (v2 : C.tmF.σ)
    (s : ℕ) (c c' : C.tmG.Cfg)
    (heval : (flip bind C.tmG.step)^[s] (some c) = some c') :
    (flip bind C.cTM.step)^[s] (some (C.embedG v1 v2 c)) =
      some (C.embedG v1 v2 c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, zz01] at heval ⊢
    rcases c with ⟨_ | lg, vg, Sg⟩
    · change (flip bind C.tmG.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmG.step)^[s] (some (TM2.stepAux (C.tmG.m lg) vg Sg)) = some c' at heval
      have hstep : C.cTM.step (C.embedG v1 v2 ⟨some lg, vg, Sg⟩) =
          some (C.embedG v1 v2 (TM2.stepAux (C.tmG.m lg) vg Sg)) :=
        congrArg some (comp_stepAux_liftG C v1 v2 (C.tmG.m lg) vg Sg)
      rw [hstep]; exact ih _ heval

private lemma comp_phase0 (C : CompData) (ws : List Bool)
    (S : ∀ k : C.CK, List (C.cΓ k))
    (hw : S (Sum.inr (Sum.inl C.tmF.k₁)) = ws.map C.outF.invFun) :
    ∃ S₁ : ∀ k : C.CK, List (C.cΓ k),
      (flip bind C.cTM.step)^[ws.length + 1] (some (C.mkCfg (some (Sum.inl 0)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S₁) ∧
      S₁ (Sum.inr (Sum.inl C.tmF.k₁)) = [] ∧
      S₁ (Sum.inl ()) = ws.reverse ++ S (Sum.inl ()) ∧
      ∀ k, k ≠ Sum.inr (Sum.inl C.tmF.k₁) → k ≠ Sum.inl () → S₁ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, zz01]
      change TM2.step C.cStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) []⟩
      simp [CompData.cStmt, hw]
    · intro k hkf1 _
      exact Function.update_of_ne hkf1 _ _
  | cons b ws ih =>
    let S' : ∀ k : C.CK, List (C.cΓ k) := Function.update
      (Function.update S (Sum.inr (Sum.inl C.tmF.k₁)) (ws.map C.outF.invFun))
      (Sum.inl ()) (b :: S (Sum.inl ()))
    have hstep : C.cTM.step (C.mkCfg (some (Sum.inl 0)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 0)) C.initVar S') := by
      change TM2.step C.cStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 0), C.initVar, S'⟩
      simp [CompData.cStmt, hw, S']
    have hS'kf1 : S' (Sum.inr (Sum.inl C.tmF.k₁)) = ws.map C.outF.invFun := by simp [S']
    have hS'0 : S' (Sum.inl ()) = b :: S (Sum.inl ()) := by simp [S']
    obtain ⟨S₁, heval, h1kf1, h10, h1other⟩ := ih S' hS'kf1
    refine ⟨S₁, ?_, h1kf1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep]; exact heval
    · rw [h10, hS'0, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hkf1 hk0
      rw [h1other k hkf1 hk0]
      simp [S', Function.update_of_ne hk0, Function.update_of_ne hkf1]

private lemma comp_phase1 (C : CompData) (zs : List Bool)
    (S : ∀ k : C.CK, List (C.cΓ k))
    (hz : S (Sum.inl ()) = zs) :
    ∃ S₂ : ∀ k : C.CK, List (C.cΓ k),
      (flip bind C.cTM.step)^[zs.length + 1] (some (C.mkCfg (some (Sum.inl 1)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂) ∧
      S₂ (Sum.inl ()) = [] ∧
      S₂ (Sum.inr (Sum.inr C.tmG.k₀)) =
        zs.reverse.map C.inG.invFun ++ S (Sum.inr (Sum.inr C.tmG.k₀)) ∧
      ∀ k, k ≠ Sum.inl () → k ≠ Sum.inr (Sum.inr C.tmG.k₀) → S₂ k = S k := by
  induction zs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl ()) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, zz01]
      change TM2.step C.cStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inr (Sum.inr C.tmG.main)), C.initVar, Function.update S (Sum.inl ()) []⟩
      simp [CompData.cStmt, hz]
    · intro k hk0 _
      exact Function.update_of_ne hk0 _ _
  | cons b zs ih =>
    let S' : ∀ k : C.CK, List (C.cΓ k) := Function.update
      (Function.update S (Sum.inl ()) zs)
      (Sum.inr (Sum.inr C.tmG.k₀))
      (C.inG.invFun b :: S (Sum.inr (Sum.inr C.tmG.k₀)))
    have hstep : C.cTM.step (C.mkCfg (some (Sum.inl 1)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S') := by
      change TM2.step C.cStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, S'⟩
      simp [CompData.cStmt, hz, S']
    have hS'0 : S' (Sum.inl ()) = zs := by simp [S']
    have hS'kg0 : S' (Sum.inr (Sum.inr C.tmG.k₀)) =
        C.inG.invFun b :: S (Sum.inr (Sum.inr C.tmG.k₀)) := by simp [S']
    obtain ⟨S₂, heval, h20, h2kg0, h2other⟩ := ih S' hS'0
    refine ⟨S₂, ?_, h20, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep]; exact heval
    · rw [h2kg0, hS'kg0, List.reverse_cons, List.map_append, List.append_assoc, List.map_singleton,
        List.singleton_append]
    · intro k hk0 hkg0
      rw [h2other k hk0 hkg0]
      simp [S', Function.update_of_ne hkg0, Function.update_of_ne hk0]

theorem zz00 {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β} {g : β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => g (f x)) := by
  rcases hf with ⟨Mf⟩
  rcases hg with ⟨Mg⟩
  let C : CompData := {
    tmF := Mf.tm
    tmG := Mg.tm
    outF := Mf.outputAlphabet
    inG := Mg.inputAlphabet
  }
  let Bf : ℕ := maxPushes C.tmF
  let polyY : Polynomial ℕ := Polynomial.X + Mf.time * Polynomial.C Bf
  let totalTime : Polynomial ℕ :=
    Mf.time + Polynomial.C 2 * polyY + Polynomial.C 2 + Mg.time.comp polyY
  have hout : ∀ x : α, Nonempty (TM2OutputsInTime C.cTM
      (List.map Mf.inputAlphabet.invFun ((BitstringEncoding.toEncoding (α := α)).encode x))
      (some (List.map Mg.outputAlphabet.invFun
        ((BitstringEncoding.toEncoding (α := γ)).encode (g (f x)))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α)).encode x).length)) := fun x => by
    let L : List Bool := bitEncode x
    let Y : List Bool := bitEncode (f x)
    let Z : List Bool := bitEncode (g (f x))
    change Nonempty (TM2OutputsInTime C.cTM (L.map Mf.inputAlphabet.invFun)
      (some (Z.map Mg.outputAlphabet.invFun)) (totalTime.eval L.length))
    have hMf_out : TM2OutputsInTime C.tmF (L.map Mf.inputAlphabet.invFun)
        (some (Y.map C.outF.invFun)) (Mf.time.eval L.length) := Mf.outputsFun x
    have hMg_out : TM2OutputsInTime C.tmG (Y.map C.inG.invFun)
        (some (Z.map Mg.outputAlphabet.invFun)) (Mg.time.eval Y.length) := Mg.outputsFun (f x)
    have hY_len : Y.length ≤ L.length + hMf_out.steps * Bf := by
      have hlen1 := evals_stk_length_le C.tmF hMf_out.steps _ _ hMf_out.evals_in_steps C.tmF.k₁
      rw [haltList_stk_k1, List.length_map] at hlen1
      have hlen0 := initList_stk_length_le C.tmF (L.map Mf.inputAlphabet.invFun) C.tmF.k₁
      rw [List.length_map] at hlen0
      exact le_trans hlen1 (Nat.add_le_add_right hlen0 _)
    have hY_poly : Y.length ≤ polyY.eval L.length := by
      have h1 : hMf_out.steps * Bf ≤ Mf.time.eval L.length * Bf :=
        Nat.mul_le_mul_right Bf hMf_out.steps_le_m
      simp only [polyY, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    have hMg_steps_le : hMg_out.steps ≤ (Mg.time.comp polyY).eval L.length := by
      rw [Polynomial.eval_comp]
      exact le_trans hMg_out.steps_le_m (poly_eval_mono Mg.time hY_poly)
    have hinit_eq : initList C.cTM (L.map Mf.inputAlphabet.invFun) =
        C.embedF (Sum.inl 0) none C.tmG.initialState
          (initList C.tmF (L.map Mf.inputAlphabet.invFun)) := by
      dsimp [CompData.embedF, CompData.mkCfg, initList, CompData.cTM]
      congr 1; funext k; rcases k with (_ | kf | _)
      · simp
      · by_cases hkf : kf = C.tmF.k₀
        · subst hkf; simp
        · simp [hkf]
      · simp
    have hp0 := comp_sim_tmF C none C.tmG.initialState hMf_out.steps _ _ hMf_out.evals_in_steps
    let c1 := C.embedF (Sum.inl 0) none C.tmG.initialState
      (haltList C.tmF (Y.map C.outF.invFun))
    have hc1_eq : c1 = C.mkCfg (some (Sum.inl 0)) C.initVar c1.stk := rfl
    have hc1_kf1 : c1.stk (Sum.inr (Sum.inl C.tmF.k₁)) = Y.map C.outF.invFun := by
      dsimp [c1, CompData.embedF]; simp [haltList]
    obtain ⟨S₁, hp1, hS1_kf1, hS1_0, hS1_other⟩ := comp_phase0 C Y c1.stk hc1_kf1
    have hc1_0 : c1.stk (Sum.inl ()) = [] := rfl
    rw [hc1_0, List.append_nil] at hS1_0
    obtain ⟨S₂, hp2, hS2_0, hS2_kg0, hS2_other⟩ := comp_phase1 C Y.reverse S₁ hS1_0
    have hS1_kg0 : S₁ (Sum.inr (Sum.inr C.tmG.k₀)) = [] := by
      rw [hS1_other _ (by simp) (by simp)]; rfl
    rw [List.reverse_reverse, hS1_kg0, List.append_nil] at hS2_kg0
    have hcfg3_eq : C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂ =
        C.embedG none C.tmF.initialState (initList C.tmG (Y.map C.inG.invFun)) := by
      dsimp [CompData.embedG, CompData.mkCfg, CompData.initVar, initList]
      congr 1; funext k; rcases k with (_ | kf | kg)
      · simp [hS2_0]
      · simp only [CompData.mergeG]
        rw [hS2_other _ (by simp) (by simp)]
        by_cases hkf1 : kf = C.tmF.k₁
        · subst hkf1; exact hS1_kf1
        · rw [hS1_other _ (by simp [hkf1]) (by simp)]
          dsimp [c1, CompData.embedF, haltList]; simp [hkf1]
      · by_cases hkg0 : kg = C.tmG.k₀
        · subst hkg0; simp [hS2_kg0]
        · simp only [CompData.mergeG, hkg0, ↓reduceDIte]
          rw [hS2_other _ (by simp) (by simp [hkg0]), hS1_other _ (by simp) (by simp)]
          rfl
    have hp3 := comp_sim_tmG C none C.tmF.initialState hMg_out.steps _ _ hMg_out.evals_in_steps
    have hhalt_eq : C.embedG none C.tmF.initialState
        (haltList C.tmG (Z.map Mg.outputAlphabet.invFun)) =
        haltList C.cTM (Z.map Mg.outputAlphabet.invFun) := by
      dsimp [CompData.embedG, CompData.mkCfg, haltList, CompData.cTM]
      congr 1; funext k; rcases k with (_ | _ | kg)
      · simp
      · simp
      · by_cases hkg1 : kg = C.tmG.k₁
        · subst hkg1; simp
        · simp [hkg1]
    let e0 : EvalsTo C.cTM.step (initList C.cTM (L.map Mf.inputAlphabet.invFun)) (some c1) :=
      ⟨hMf_out.steps, by rw [hinit_eq]; exact hp0⟩
    let e1 : EvalsTo C.cTM.step c1
        (some (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)) :=
      EvalsTo.trans C.cTM.step _ _ _
        ⟨Y.length + 1, by rw [hc1_eq]; exact hp1⟩
        ⟨Y.reverse.length + 1, hp2⟩
    let e2 : EvalsTo C.cTM.step (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)
        (some (haltList C.cTM (Z.map Mg.outputAlphabet.invFun))) :=
      ⟨hMg_out.steps, by rw [hcfg3_eq, ← hhalt_eq]; exact hp3⟩
    let eAll := EvalsTo.trans C.cTM.step _ _ _ e0 (EvalsTo.trans C.cTM.step _ _ _ e1 e2)
    refine ⟨⟨eAll, ?_⟩⟩
    dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
    have hMf_le := hMf_out.steps_le_m
    simp only [List.length_reverse, totalTime, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C]
    omega
  exact ⟨{
    tm := C.cTM
    inputAlphabet := Mf.inputAlphabet
    outputAlphabet := Mg.outputAlphabet
    time := totalTime
    outputsFun := fun x => Classical.choice (hout x)
  }⟩

private structure PairIdData where
  tmF : FinTM2
  inF : tmF.Γ tmF.k₀ ≃ Bool
  outF : tmF.Γ tmF.k₁ ≃ Bool

private abbrev PairIdData.PK (D : PairIdData) : Type := Fin 4 ⊕ D.tmF.K
private abbrev PairIdData.PΛ (D : PairIdData) : Type := Fin 5 ⊕ D.tmF.Λ
private abbrev PairIdData.Pσ (D : PairIdData) : Type := Option Bool × D.tmF.σ

private abbrev PairIdData.pΓ (D : PairIdData) : D.PK → Type
  | Sum.inl _ => Bool
  | Sum.inr kf => D.tmF.Γ kf

private def PairIdData.liftF (D : PairIdData) (next : D.PΛ) :
    TM2.Stmt D.tmF.Γ D.tmF.Λ D.tmF.σ → TM2.Stmt D.pΓ D.PΛ D.Pσ
  | .push k f q => .push (Sum.inr k) (fun v => f v.2) (D.liftF next q)
  | .peek k f q => .peek (Sum.inr k) (fun v o => (v.1, f v.2 o)) (D.liftF next q)
  | .pop k f q => .pop (Sum.inr k) (fun v o => (v.1, f v.2 o)) (D.liftF next q)
  | .load a q => .load (fun v => (v.1, a v.2)) (D.liftF next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2) (D.liftF next q₁) (D.liftF next q₂)
  | .goto l => .goto (fun v => Sum.inr (l v.2))
  | .halt => .goto (fun _ => next)

private def PairIdData.pStmt (D : PairIdData) : D.PΛ → TM2.Stmt D.pΓ D.PΛ D.Pσ
  | Sum.inl 0 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.push (Sum.inl 2) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2))
              (.goto (fun _ => Sum.inl 0)))))
        (.goto (fun _ => Sum.inl 1)))
  | Sum.inl 1 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr D.tmF.k₀) (fun v => D.inF.invFun (v.1.getD false))
          (.load (fun v => (none, v.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr D.tmF.main)))
  | Sum.inl 2 =>
    .pop (Sum.inr D.tmF.k₁) (fun v o => (o.map D.outF.toFun, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2))
            (.goto (fun _ => Sum.inl 2))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 3 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 3) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2))
            (.goto (fun _ => Sum.inl 3))))
        (.push (Sum.inl 3) (fun _ => false)
          (.goto (fun _ => Sum.inl 4))))
  | Sum.inl 4 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 3) (fun v => v.1.getD false)
          (.push (Sum.inl 3) (fun _ => true)
            (.load (fun v => (none, v.2))
              (.goto (fun _ => Sum.inl 4)))))
        .halt)
  | Sum.inr lf => D.liftF (Sum.inl 2) (D.tmF.m lf)

private abbrev PairIdData.pTM (D : PairIdData) : FinTM2 where
  K := D.PK
  k₀ := Sum.inl 0
  k₁ := Sum.inl 3
  Γ := D.pΓ
  Λ := D.PΛ
  main := Sum.inl 0
  σ := D.Pσ
  initialState := (none, D.tmF.initialState)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := D.pStmt

private abbrev PairIdData.mkCfg (D : PairIdData) (l : Option D.PΛ) (v : D.Pσ)
    (S : ∀ k : D.PK, List (D.pΓ k)) : D.pTM.Cfg :=
  ⟨l, v, S⟩

private abbrev PairIdData.initVar (D : PairIdData) : D.Pσ :=
  (none, D.tmF.initialState)

@[simp]
private def PairIdData.mergeF (D : PairIdData)
    (baseStk : ∀ k : D.PK, List (D.pΓ k))
    (Sf : ∀ kf, List (D.tmF.Γ kf)) : ∀ k : D.PK, List (D.pΓ k)
  | Sum.inr kf => Sf kf
  | other => baseStk other

private def PairIdData.embedF (D : PairIdData) (next : D.PΛ) (v1 : Option Bool)
    (baseStk : ∀ k : D.PK, List (D.pΓ k)) (c : D.tmF.Cfg) : D.pTM.Cfg :=
  D.mkCfg
    (match c.l with
      | some lf => some (Sum.inr lf)
      | none => some next)
    (v1, c.var)
    (D.mergeF baseStk c.stk)

private lemma pairId_stepAux_liftF (D : PairIdData) (next : D.PΛ) (v1 : Option Bool)
    (baseStk : ∀ k : D.PK, List (D.pΓ k))
    (q : TM2.Stmt D.tmF.Γ D.tmF.Λ D.tmF.σ) (vf : D.tmF.σ) (Sf : ∀ kf, List (D.tmF.Γ kf)) :
    TM2.stepAux (D.liftF next q) (v1, vf) (D.mergeF baseStk Sf) =
      D.embedF next v1 baseStk (TM2.stepAux q vf Sf) := by
  induction q generalizing vf Sf with
  | push kf f q ih =>
    simp only [PairIdData.liftF, TM2.stepAux]
    have hupd : Function.update (D.mergeF baseStk Sf) (Sum.inr kf)
        (f vf :: D.mergeF baseStk Sf (Sum.inr kf)) =
        D.mergeF baseStk (Function.update Sf kf (f vf :: Sf kf)) := by
      funext k; rcases k with (_ | k')
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vf _
  | peek _ _ _ ih => simp only [PairIdData.liftF, TM2.stepAux, PairIdData.mergeF]; exact ih _ Sf
  | pop kf f q ih =>
    simp only [PairIdData.liftF, TM2.stepAux]
    have hupd : Function.update (D.mergeF baseStk Sf) (Sum.inr kf)
        (D.mergeF baseStk Sf (Sum.inr kf)).tail =
        D.mergeF baseStk (Function.update Sf kf (Sf kf).tail) := by
      funext k; rcases k with (_ | k')
      · simp
      · by_cases hk : k' = kf
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [PairIdData.liftF, TM2.stepAux]; exact ih _ Sf
  | branch p _ _ ih₁ ih₂ =>
    simp only [PairIdData.liftF, TM2.stepAux]
    cases p vf
    · simp only [Bool.cond_false]; exact ih₂ vf Sf
    · simp only [Bool.cond_true]; exact ih₁ vf Sf
  | goto _ => rfl
  | halt => rfl

private lemma pairId_sim_tmF (D : PairIdData) (v1 : Option Bool)
    (baseStk : ∀ k : D.PK, List (D.pΓ k))
    (s : ℕ) (c c' : D.tmF.Cfg)
    (heval : (flip bind D.tmF.step)^[s] (some c) = some c') :
    (flip bind D.pTM.step)^[s] (some (D.embedF (Sum.inl 2) v1 baseStk c)) =
      some (D.embedF (Sum.inl 2) v1 baseStk c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, zz01] at heval ⊢
    rcases c with ⟨_ | lf, vf, Sf⟩
    · change (flip bind D.tmF.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind D.tmF.step)^[s] (some (TM2.stepAux (D.tmF.m lf) vf Sf)) = some c' at heval
      have hstep : D.pTM.step (D.embedF (Sum.inl 2) v1 baseStk ⟨some lf, vf, Sf⟩) =
          some (D.embedF (Sum.inl 2) v1 baseStk (TM2.stepAux (D.tmF.m lf) vf Sf)) :=
        congrArg some (pairId_stepAux_liftF D (Sum.inl 2) v1 baseStk (D.tmF.m lf) vf Sf)
      rw [hstep]; exact ih _ heval

private lemma pairId_p0 (D : PairIdData) (xs : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (h0 : S (Sum.inl 0) = xs) :
    ∃ S₁ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[xs.length + 1] (some (D.mkCfg (some (Sum.inl 0)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inl 1)) D.initVar S₁) ∧
      S₁ (Sum.inl 0) = [] ∧
      S₁ (Sum.inl 1) = xs.reverse ++ S (Sum.inl 1) ∧
      S₁ (Sum.inl 2) = xs.reverse ++ S (Sum.inl 2) ∧
      ∀ k, k ≠ Sum.inl 0 → k ≠ Sum.inl 1 → k ≠ Sum.inl 2 → S₁ k = S k := by
  induction xs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 0) [], ?_, by simp, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, zz01]
      change TM2.step D.pStmt ⟨some (Sum.inl 0), D.initVar, S⟩ =
        some ⟨some (Sum.inl 1), D.initVar, Function.update S (Sum.inl 0) []⟩
      simp [PairIdData.pStmt, h0]
    · intro k hk0 _ _
      exact Function.update_of_ne hk0 _ _
  | cons b xs ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) :=
      Function.update
        (Function.update (Function.update S (Sum.inl 0) xs) (Sum.inl 1) (b :: S (Sum.inl 1)))
        (Sum.inl 2) (b :: S (Sum.inl 2))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 0)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 0)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 0), D.initVar, S⟩ =
        some ⟨some (Sum.inl 0), D.initVar, S'⟩
      simp [PairIdData.pStmt, h0, S']
    have hS'0 : S' (Sum.inl 0) = xs := by simp [S']
    have hS'1 : S' (Sum.inl 1) = b :: S (Sum.inl 1) := by simp [S']
    have hS'2 : S' (Sum.inl 2) = b :: S (Sum.inl 2) := by simp [S']
    obtain ⟨S₁, heval, h10, h11, h12, h1other⟩ := ih S' hS'0
    refine ⟨S₁, ?_, h10, ?_, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep]; exact heval
    · rw [h11, hS'1, List.reverse_cons, List.append_assoc, List.singleton_append]
    · rw [h12, hS'2, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hk0 hk1 hk2
      rw [h1other k hk0 hk1 hk2]
      simp [S', Function.update_of_ne hk2, Function.update_of_ne hk1, Function.update_of_ne hk0]

private lemma pairId_p1 (D : PairIdData) (ys : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (h1 : S (Sum.inl 1) = ys) :
    ∃ S₂ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[ys.length + 1] (some (D.mkCfg (some (Sum.inl 1)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inr D.tmF.main)) D.initVar S₂) ∧
      S₂ (Sum.inl 1) = [] ∧
      S₂ (Sum.inr D.tmF.k₀) = ys.reverse.map D.inF.invFun ++ S (Sum.inr D.tmF.k₀) ∧
      ∀ k, k ≠ Sum.inl 1 → k ≠ Sum.inr D.tmF.k₀ → S₂ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 1) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, zz01]
      change TM2.step D.pStmt ⟨some (Sum.inl 1), D.initVar, S⟩ =
        some ⟨some (Sum.inr D.tmF.main), D.initVar, Function.update S (Sum.inl 1) []⟩
      simp [PairIdData.pStmt, h1]
    · intro k hk1 _
      exact Function.update_of_ne hk1 _ _
  | cons b ys ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 1) ys)
      (Sum.inr D.tmF.k₀) (D.inF.invFun b :: S (Sum.inr D.tmF.k₀))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 1)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 1)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 1), D.initVar, S⟩ =
        some ⟨some (Sum.inl 1), D.initVar, S'⟩
      simp [PairIdData.pStmt, h1, S']
    have hS'1 : S' (Sum.inl 1) = ys := by simp [S']
    have hS'kf : S' (Sum.inr D.tmF.k₀) = D.inF.invFun b :: S (Sum.inr D.tmF.k₀) := by simp [S']
    obtain ⟨S₂, heval, h21, h2kf, h2other⟩ := ih S' hS'1
    refine ⟨S₂, ?_, h21, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep]; exact heval
    · rw [h2kf, hS'kf, List.reverse_cons, List.map_append, List.append_assoc, List.map_singleton,
        List.singleton_append]
    · intro k hk1 hkf
      rw [h2other k hk1 hkf]
      simp [S', Function.update_of_ne hkf, Function.update_of_ne hk1]

private lemma pairId_p2 (D : PairIdData) (ws : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (hw : S (Sum.inr D.tmF.k₁) = ws.map D.outF.invFun) :
    ∃ S₄ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[ws.length + 1] (some (D.mkCfg (some (Sum.inl 2)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inl 3)) D.initVar S₄) ∧
      S₄ (Sum.inr D.tmF.k₁) = [] ∧
      S₄ (Sum.inl 1) = ws.reverse ++ S (Sum.inl 1) ∧
      ∀ k, k ≠ Sum.inr D.tmF.k₁ → k ≠ Sum.inl 1 → S₄ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr D.tmF.k₁) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, zz01]
      change TM2.step D.pStmt ⟨some (Sum.inl 2), D.initVar, S⟩ =
        some ⟨some (Sum.inl 3), D.initVar, Function.update S (Sum.inr D.tmF.k₁) []⟩
      simp [PairIdData.pStmt, hw]
    · intro k hkf1 _
      exact Function.update_of_ne hkf1 _ _
  | cons b ws ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inr D.tmF.k₁) (ws.map D.outF.invFun))
      (Sum.inl 1) (b :: S (Sum.inl 1))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 2)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 2)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 2), D.initVar, S⟩ =
        some ⟨some (Sum.inl 2), D.initVar, S'⟩
      simp [PairIdData.pStmt, hw, S']
    have hS'kf1 : S' (Sum.inr D.tmF.k₁) = ws.map D.outF.invFun := by simp [S']
    have hS'1 : S' (Sum.inl 1) = b :: S (Sum.inl 1) := by simp [S']
    obtain ⟨S₄, heval, h4kf1, h41, h4other⟩ := ih S' hS'kf1
    refine ⟨S₄, ?_, h4kf1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep]; exact heval
    · rw [h41, hS'1, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hkf1 hk1
      rw [h4other k hkf1 hk1]
      simp [S', Function.update_of_ne hk1, Function.update_of_ne hkf1]

private lemma pairId_p3 (D : PairIdData) (zs : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k)) (hz : S (Sum.inl 1) = zs) :
    ∃ S₅ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[zs.length + 1] (some (D.mkCfg (some (Sum.inl 3)) D.initVar S)) =
        some (D.mkCfg (some (Sum.inl 4)) D.initVar S₅) ∧
      S₅ (Sum.inl 1) = [] ∧
      S₅ (Sum.inl 3) = false :: (zs.reverse ++ S (Sum.inl 3)) ∧
      ∀ k, k ≠ Sum.inl 1 → k ≠ Sum.inl 3 → S₅ k = S k := by
  induction zs generalizing S with
  | nil =>
    let S₅ : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 1) [])
      (Sum.inl 3) (false :: S (Sum.inl 3))
    refine ⟨S₅, ?_, by simp [S₅], by simp [S₅], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, zz01]
      change TM2.step D.pStmt ⟨some (Sum.inl 3), D.initVar, S⟩ =
        some ⟨some (Sum.inl 4), D.initVar, S₅⟩
      simp [PairIdData.pStmt, hz, S₅]
    · intro k hk1 hk3
      simp [S₅, Function.update_of_ne hk3, Function.update_of_ne hk1]
  | cons b zs ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 1) zs)
      (Sum.inl 3) (b :: S (Sum.inl 3))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 3)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 3)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 3), D.initVar, S⟩ =
        some ⟨some (Sum.inl 3), D.initVar, S'⟩
      simp [PairIdData.pStmt, hz, S']
    have hS'1 : S' (Sum.inl 1) = zs := by simp [S']
    have hS'3 : S' (Sum.inl 3) = b :: S (Sum.inl 3) := by simp [S']
    obtain ⟨S₅, heval, h51, h53, h5other⟩ := ih S' hS'1
    refine ⟨S₅, ?_, h51, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep]; exact heval
    · rw [h53, hS'3, List.reverse_cons, List.append_assoc, List.singleton_append]
    · intro k hk1 hk3
      rw [h5other k hk1 hk3]
      simp [S', Function.update_of_ne hk3, Function.update_of_ne hk1]

private lemma pairId_p4 (D : PairIdData) (rs acc : List Bool)
    (S : ∀ k : D.PK, List (D.pΓ k))
    (hr : S (Sum.inl 2) = rs) (hacc : S (Sum.inl 3) = acc) :
    ∃ S₆ : ∀ k : D.PK, List (D.pΓ k),
      (flip bind D.pTM.step)^[rs.length + 1] (some (D.mkCfg (some (Sum.inl 4)) D.initVar S)) =
        some (D.mkCfg none D.initVar S₆) ∧
      S₆ (Sum.inl 2) = [] ∧
      S₆ (Sum.inl 3) = delimitRevAux rs acc ∧
      ∀ k, k ≠ Sum.inl 2 → k ≠ Sum.inl 3 → S₆ k = S k := by
  induction rs generalizing acc S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 2) [], ?_, by simp, by simp [delimitRevAux, hacc], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, zz01]
      change TM2.step D.pStmt ⟨some (Sum.inl 4), D.initVar, S⟩ =
        some ⟨none, D.initVar, Function.update S (Sum.inl 2) []⟩
      simp [PairIdData.pStmt, hr]
    · intro k hk2 _
      exact Function.update_of_ne hk2 _ _
  | cons b rs ih =>
    let S' : ∀ k : D.PK, List (D.pΓ k) := Function.update
      (Function.update S (Sum.inl 2) rs)
      (Sum.inl 3) (true :: b :: S (Sum.inl 3))
    have hstep : D.pTM.step (D.mkCfg (some (Sum.inl 4)) D.initVar S) =
        some (D.mkCfg (some (Sum.inl 4)) D.initVar S') := by
      change TM2.step D.pStmt ⟨some (Sum.inl 4), D.initVar, S⟩ =
        some ⟨some (Sum.inl 4), D.initVar, S'⟩
      simp [PairIdData.pStmt, hr, S']
    have hS'2 : S' (Sum.inl 2) = rs := by simp [S']
    have hS'3 : S' (Sum.inl 3) = true :: b :: acc := by simp [S', hacc]
    obtain ⟨S₆, heval, h62, h63, h6other⟩ := ih (true :: b :: acc) S' hS'2 hS'3
    refine ⟨S₆, ?_, h62, h63, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep]; exact heval
    · intro k hk2 hk3
      rw [h6other k hk2 hk3]
      simp [S', Function.update_of_ne hk3, Function.update_of_ne hk2]

theorem isPolyTime_pairId {α β : Type}
    [BitstringEncoding α] [BitstringEncoding β]
    {f : α → β} (hf : IsPolyTime f) :
    IsPolyTime (fun x => (x, f x)) := by
  rcases hf with ⟨Mf⟩
  let D : PairIdData := {
    tmF := Mf.tm
    inF := Mf.inputAlphabet
    outF := Mf.outputAlphabet
  }
  let Bf : ℕ := maxPushes D.tmF
  let polyY : Polynomial ℕ := Polynomial.X + Mf.time * Polynomial.C Bf
  let totalTime : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 5 + Mf.time + Polynomial.C 2 * polyY
  have hout : ∀ x : α, Nonempty (TM2OutputsInTime D.pTM
      (List.map (Equiv.refl Bool).invFun ((BitstringEncoding.toEncoding (α := α)).encode x))
      (some (List.map (Equiv.refl Bool).invFun
        ((BitstringEncoding.toEncoding (α := α × β)).encode (x, f x))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α)).encode x).length)) := fun x => by
    let L : List Bool := bitEncode x
    let Y : List Bool := bitEncode (f x)
    change Nonempty (TM2OutputsInTime D.pTM (List.map (Equiv.refl Bool).invFun L)
      (some (List.map (Equiv.refl Bool).invFun (delimit L ++ Y))) (totalTime.eval L.length))
    have hmapL : List.map (Equiv.refl Bool).invFun L = L := by simp [Equiv.refl]
    have hmapP : List.map (Equiv.refl Bool).invFun (delimit L ++ Y) = delimit L ++ Y := by
      simp [Equiv.refl]
    rw [hmapL, hmapP]
    have hMf_out : TM2OutputsInTime D.tmF (L.map D.inF.invFun)
        (some (Y.map D.outF.invFun)) (Mf.time.eval L.length) := Mf.outputsFun x
    have hY_len : Y.length ≤ L.length + hMf_out.steps * Bf := by
      have hlen1 := evals_stk_length_le D.tmF hMf_out.steps _ _ hMf_out.evals_in_steps D.tmF.k₁
      rw [haltList_stk_k1, List.length_map] at hlen1
      have hlen0 := initList_stk_length_le D.tmF (L.map D.inF.invFun) D.tmF.k₁
      rw [List.length_map] at hlen0
      exact le_trans hlen1 (Nat.add_le_add_right hlen0 _)
    have hY_poly : Y.length ≤ polyY.eval L.length := by
      have h1 : hMf_out.steps * Bf ≤ Mf.time.eval L.length * Bf :=
        Nat.mul_le_mul_right Bf hMf_out.steps_le_m
      simp only [polyY, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    let c0 := initList D.pTM L
    have hc0_eq : c0 = D.mkCfg (some (Sum.inl 0)) D.initVar c0.stk := rfl
    have hc0_in : c0.stk (Sum.inl 0) = L := by simp [c0, PairIdData.pTM, initList]
    have hc0_other : ∀ k : D.PK, k ≠ Sum.inl 0 → c0.stk k = [] := by
      intro k hk; simp [c0, PairIdData.pTM, initList, hk]
    obtain ⟨S₁, hp0, hS1_0, hS1_1, hS1_2, hS1_other⟩ := pairId_p0 D L c0.stk hc0_in
    rw [hc0_other (Sum.inl 1) (by simp), List.append_nil] at hS1_1
    rw [hc0_other (Sum.inl 2) (by simp), List.append_nil] at hS1_2
    obtain ⟨S₂, hp1, hS2_1, hS2_kf0, hS2_other⟩ := pairId_p1 D L.reverse S₁ hS1_1
    have hS1_kf0 : S₁ (Sum.inr D.tmF.k₀) = [] := by
      rw [hS1_other _ (by simp) (by simp) (by simp)]; exact hc0_other _ (by simp)
    rw [List.reverse_reverse, hS1_kf0, List.append_nil] at hS2_kf0
    have hcfg2_eq : D.mkCfg (some (Sum.inr D.tmF.main)) D.initVar S₂ =
        D.embedF (Sum.inl 2) none S₂ (initList D.tmF (L.map D.inF.invFun)) := by
      dsimp [PairIdData.embedF, PairIdData.mkCfg, PairIdData.initVar, initList]
      congr 1; funext k; rcases k with (_ | kf)
      · rfl
      · by_cases hkf : kf = D.tmF.k₀
        · subst hkf; simp [hS2_kf0]
        · simp only [PairIdData.mergeF, hkf, ↓reduceDIte]
          rw [hS2_other _ (by simp) (by simp [hkf]),
            hS1_other _ (by simp) (by simp) (by simp), hc0_other _ (by simp)]
    have hp2 := pairId_sim_tmF D none S₂ hMf_out.steps _ _ hMf_out.evals_in_steps
    let c3 := D.embedF (Sum.inl 2) none S₂ (haltList D.tmF (Y.map D.outF.invFun))
    have hc3_eq : c3 = D.mkCfg (some (Sum.inl 2)) D.initVar c3.stk := rfl
    have hc3_kf1 : c3.stk (Sum.inr D.tmF.k₁) = Y.map D.outF.invFun := by
      dsimp [c3, PairIdData.embedF]; simp [haltList]
    obtain ⟨S₄, hp3, hS4_kf1, hS4_1, hS4_other⟩ := pairId_p2 D Y c3.stk hc3_kf1
    have hc3_1 : c3.stk (Sum.inl 1) = [] := by
      dsimp [c3, PairIdData.embedF]; exact hS2_1
    rw [hc3_1, List.append_nil] at hS4_1
    obtain ⟨S₅, hp4, hS5_1, hS5_3, hS5_other⟩ := pairId_p3 D Y.reverse S₄ hS4_1
    have hS4_3 : S₄ (Sum.inl 3) = [] := by
      rw [hS4_other _ (by simp) (by simp)]
      dsimp [c3, PairIdData.embedF]
      rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
        hc0_other _ (by simp)]
    rw [List.reverse_reverse, hS4_3, List.append_nil] at hS5_3
    have hS5_2 : S₅ (Sum.inl 2) = L.reverse := by
      rw [hS5_other _ (by simp) (by simp), hS4_other _ (by simp) (by simp)]
      dsimp [c3, PairIdData.embedF]
      rw [hS2_other _ (by simp) (by simp)]; exact hS1_2
    obtain ⟨S₆, hp5, hS6_2, hS6_3, hS6_other⟩ :=
      pairId_p4 D L.reverse (false :: Y) S₅ hS5_2 hS5_3
    rw [delimitRevAux_reverse] at hS6_3
    have hhalt_eq : D.mkCfg none D.initVar S₆ = haltList D.pTM (delimit L ++ Y) := by
      dsimp [PairIdData.mkCfg, PairIdData.initVar, haltList, PairIdData.pTM]
      congr 1; funext k; rcases k with (i | kf)
      · fin_cases i
        · rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
            hS4_other _ (by simp) (by simp)]
          dsimp [c3, PairIdData.embedF]
          rw [hS2_other _ (by simp) (by simp)]; exact hS1_0
        · rw [hS6_other _ (by simp) (by simp)]; exact hS5_1
        · exact hS6_2
        · simp [hS6_3]
      · simp only [show (Sum.inr kf : D.PK) ≠ Sum.inl 3 by simp, ↓reduceDIte]
        rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp)]
        by_cases hkf1 : kf = D.tmF.k₁
        · subst hkf1; exact hS4_kf1
        · rw [hS4_other _ (by simp [hkf1]) (by simp)]
          dsimp [c3, PairIdData.embedF, haltList]; simp [hkf1]
    let e0 : EvalsTo D.pTM.step c0 (some (D.mkCfg (some (Sum.inl 1)) D.initVar S₁)) :=
      ⟨L.length + 1, by rw [hc0_eq]; exact hp0⟩
    let e1 : EvalsTo D.pTM.step (D.mkCfg (some (Sum.inl 1)) D.initVar S₁) (some c3) :=
      EvalsTo.trans D.pTM.step _ _ _
        ⟨L.reverse.length + 1, hp1⟩
        ⟨hMf_out.steps, by rw [hcfg2_eq]; exact hp2⟩
    let e2 : EvalsTo D.pTM.step c3 (some (D.mkCfg (some (Sum.inl 4)) D.initVar S₅)) :=
      EvalsTo.trans D.pTM.step _ _ _
        ⟨Y.length + 1, by rw [hc3_eq]; exact hp3⟩
        ⟨Y.reverse.length + 1, hp4⟩
    let e3 : EvalsTo D.pTM.step (D.mkCfg (some (Sum.inl 4)) D.initVar S₅)
        (some (haltList D.pTM (delimit L ++ Y))) :=
      ⟨L.reverse.length + 1, by rw [← hhalt_eq]; exact hp5⟩
    let eAll := EvalsTo.trans D.pTM.step _ _ _ e0
      (EvalsTo.trans D.pTM.step _ _ _ e1 (EvalsTo.trans D.pTM.step _ _ _ e2 e3))
    refine ⟨⟨eAll, ?_⟩⟩
    dsimp only [eAll, e0, e1, e2, e3, EvalsTo.trans]
    have hMf_le := hMf_out.steps_le_m
    simp only [List.length_reverse, totalTime, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    omega
  exact ⟨{
    tm := D.pTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalTime
    outputsFun := fun x => Classical.choice (hout x)
  }⟩

private abbrev fstTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 0)))))
          (.load (fun _ => none) (.goto (fun _ => 1))))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 1)))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 2))))
          .halt)

private abbrev mkFstCfg (l : Option (Fin 3)) (v : Option Bool) (s0 s1 : List Bool) :
    fstTM.Cfg :=
  ⟨l, v, fun i => if i = 0 then s0 else s1⟩

private lemma fst_phase0 (xs rest acc : List Bool) :
    (flip bind fstTM.step)^[xs.length + 1] (some (mkFstCfg (some 0) none (delimit xs ++ rest) acc)) =
      some (mkFstCfg (some 1) none rest (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, zz01]
    change TM2.step fstTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [fstTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : fstTM.step (mkFstCfg (some 0) none (delimit (b :: xs) ++ rest) acc) =
        some (mkFstCfg (some 0) none (delimit xs ++ rest) (b :: acc)) := by
      change TM2.step fstTM.m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [fstTM, delimit, List.cons_append, TM2.step, TM2.stepAux, ↓reduceIte,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma fst_phase1 (rest s1 : List Bool) :
    (flip bind fstTM.step)^[rest.length + 1] (some (mkFstCfg (some 1) none rest s1)) =
      some (mkFstCfg (some 2) none [] s1) := by
  induction rest with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, zz01]
    change TM2.step fstTM.m ⟨some 1, none, _⟩ = some ⟨some 2, none, _⟩
    simp only [fstTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b rest ih =>
    have hstep : fstTM.step (mkFstCfg (some 1) none (b :: rest) s1) =
        some (mkFstCfg (some 1) none rest s1) := by
      change TM2.step fstTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [fstTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep, ih]

private lemma fst_phase2 (zs acc : List Bool) :
    (flip bind fstTM.step)^[zs.length + 1] (some (mkFstCfg (some 2) none acc zs)) =
      some (mkFstCfg none none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, zz01]
    change TM2.step fstTM.m ⟨some 2, none, _⟩ = some ⟨none, none, _⟩
    simp only [fstTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : fstTM.step (mkFstCfg (some 2) none acc (b :: zs)) =
        some (mkFstCfg (some 2) none (b :: acc) zs) := by
      change TM2.step fstTM.m ⟨some 2, none, _⟩ = some ⟨some 2, none, _⟩
      simp only [fstTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

theorem isPolyTime_fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.fst : α × β → α) := by
  refine ⟨{
    tm := fstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1
  let U : List Bool := bitEncode p.2
  change TM2OutputsInTime fstTM (List.map (Equiv.refl Bool).invFun (delimit X ++ U))
    (some (List.map (Equiv.refl Bool).invFun X))
    ((Polynomial.X + Polynomial.C 2).eval (delimit X ++ U).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList fstTM (delimit X ++ U) = mkFstCfg (some 0) none (delimit X ++ U) [] := rfl
  have hhalt : mkFstCfg none none X [] = haltList fstTM X := rfl
  have hp0 := fst_phase0 X U []
  rw [List.append_nil] at hp0
  have hp1 := fst_phase1 U X.reverse
  have hp2 := fst_phase2 X.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp2
  let e0 : EvalsTo fstTM.step (initList fstTM (delimit X ++ U))
      (some (mkFstCfg (some 1) none U X.reverse)) := ⟨X.length + 1, by rw [hinit]; exact hp0⟩
  let e1 : EvalsTo fstTM.step (mkFstCfg (some 1) none U X.reverse)
      (some (mkFstCfg (some 2) none [] X.reverse)) := ⟨U.length + 1, hp1⟩
  let e2 : EvalsTo fstTM.step (mkFstCfg (some 2) none [] X.reverse)
      (some (haltList fstTM X)) := ⟨X.reverse.length + 1, hp2⟩
  let eAll := EvalsTo.trans fstTM.step _ _ _ e0 (EvalsTo.trans fstTM.step _ _ _ e1 e2)
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
  rw [List.length_reverse, List.length_append, length_delimit]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private abbrev dropFirstTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop () (fun _ _ => none)
      (.pop () (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop () (fun _ _ => none)
            (.pop () (fun _ _ => none)
              (.goto (fun _ => ()))))
          (.load (fun _ => none) .halt)))

private abbrev mkDropCfg (l : Option Unit) (s : List Bool) : dropFirstTM.Cfg :=
  ⟨l, none, fun _ => s⟩

private lemma dropFirst_eval (xs u v : List Bool) :
    (flip bind dropFirstTM.step)^[xs.length + 1]
      (some (mkDropCfg (some ()) (delimit (delimit xs ++ u) ++ v))) =
      some (mkDropCfg none (delimit u ++ v)) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, zz01]
    change TM2.step dropFirstTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [dropFirstTM, delimit, List.cons_append, TM2.step,
      TM2.stepAux, Function.update_self, List.head?_cons, List.tail_cons, Option.getD_some,
      Bool.cond_false, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : dropFirstTM.step
        (mkDropCfg (some ()) (delimit (delimit (b :: xs) ++ u) ++ v)) =
        some (mkDropCfg (some ()) (delimit (delimit xs ++ u) ++ v)) := by
      change TM2.step dropFirstTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [dropFirstTM, delimit, List.cons_append, TM2.step, TM2.stepAux,
        Function.update_self, List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext u'; cases u'; rfl
    rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep, ih]

theorem isPolyTime_dropFirst {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ] :
    IsPolyTime (fun p : (α × β) × γ => (p.1.2, p.2)) := by
  refine ⟨{
    tm := dropFirstTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1.1
  let U : List Bool := bitEncode p.1.2
  let V : List Bool := bitEncode p.2
  change TM2OutputsInTime dropFirstTM
    (List.map (Equiv.refl Bool).invFun (delimit (delimit X ++ U) ++ V))
    (some (List.map (Equiv.refl Bool).invFun (delimit U ++ V)))
    ((Polynomial.X + Polynomial.C 1).eval (delimit (delimit X ++ U) ++ V).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList dropFirstTM (delimit (delimit X ++ U) ++ V) =
      mkDropCfg (some ()) (delimit (delimit X ++ U) ++ V) := rfl
  have hhalt : mkDropCfg none (delimit U ++ V) = haltList dropFirstTM (delimit U ++ V) := rfl
  refine ⟨⟨X.length + 1, by rw [hinit, Option.map_some, ← hhalt]; exact dropFirst_eval X U V⟩, ?_⟩
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  omega

theorem zz02 {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {a : α → β} {b : α → γ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => (a x, b x)) := by
  have hp1 : IsPolyTime (fun x => (x, a x)) := isPolyTime_pairId ha
  have hbfst : IsPolyTime (fun p : α × β => b p.1) := zz00 isPolyTime_fst hb
  have hp2 : IsPolyTime (fun p : α × β => (p, b p.1)) := isPolyTime_pairId hbfst
  have hp12 : IsPolyTime (fun x => ((x, a x), b x)) := zz00 hp1 hp2
  exact zz00 hp12 isPolyTime_dropFirst

private def delimit2RevAux : List Bool → List Bool → List Bool
  | [], acc => acc
  | b :: rest, acc => delimit2RevAux rest (true :: true :: true :: b :: acc)

private lemma delimit2RevAux_append (xs ys acc : List Bool) :
    delimit2RevAux (xs ++ ys) acc = delimit2RevAux ys (delimit2RevAux xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih => exact ih (true :: true :: true :: b :: acc)

private lemma delimit2RevAux_reverse (A B G : List Bool) :
    delimit2RevAux A.reverse (true :: false :: (delimit B ++ G)) =
      delimit (delimit A ++ B) ++ G := by
  induction A with
  | nil => rfl
  | cons b l ih =>
    simp only [List.reverse_cons, delimit2RevAux_append, ih, delimit2RevAux, delimit,
      List.cons_append]

lemma bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

lemma bitEncode_nil {α : Type} [BitstringEncoding α] :
    bitEncode ([] : List α) = [] := rfl

lemma bitEncode_cons {α : Type} [BitstringEncoding α] (a : α) (l : List α) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl

lemma bitEncode_singleton {α : Type} [BitstringEncoding α] (a : α) :
    bitEncode [a] = delimit (bitEncode a) := by
  simp [bitEncode_cons, bitEncode_nil]

lemma bitEncode_append {α : Type} [BitstringEncoding α] (xs ys : List α) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append, bitEncode_cons, ih, List.append_assoc]

lemma list_length_le_bitEncode_length {α : Type} [BitstringEncoding α] (xs : List α) :
    xs.length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => simp [bitEncode_nil]
  | cons a xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit, List.length_cons]
    omega

lemma elem_bitEncode_le_list_bitEncode {α : Type} [BitstringEncoding α]
    {a : α} {xs : List α} (ha : a ∈ xs) :
    (bitEncode a).length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    rw [bitEncode_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp ha with rfl | hmem
    · omega
    · have h1 := ih hmem; omega

private def evalsInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {b : Option σ}
    {m₁ m₂ : ℕ} (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩

private abbrev sndTM : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop () (fun _ o => o)
      (.branch (fun v => v.getD false)
        (.pop () (fun _ _ => none) (.goto (fun _ => ())))
        (.load (fun _ => none) .halt))

private abbrev mkSndCfg (l : Option Unit) (s : List Bool) : sndTM.Cfg :=
  ⟨l, none, fun _ => s⟩

private lemma snd_eval (xs u : List Bool) :
    (flip bind sndTM.step)^[xs.length + 1] (some (mkSndCfg (some ()) (delimit xs ++ u))) =
      some (mkSndCfg none u) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, zz01]
    change TM2.step sndTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [sndTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, Function.update_self,
      List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_false, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext u'; cases u'; rfl
  | cons b xs ih =>
    have hstep : sndTM.step (mkSndCfg (some ()) (delimit (b :: xs) ++ u)) =
        some (mkSndCfg (some ()) (delimit xs ++ u)) := by
      change TM2.step sndTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [sndTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext u'; cases u'; rfl
    rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep, ih]

theorem isPolyTime_snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.snd : α × β → β) := by
  refine ⟨{
    tm := sndTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1
  let U : List Bool := bitEncode p.2
  change TM2OutputsInTime sndTM (List.map (Equiv.refl Bool).invFun (delimit X ++ U))
    (some (List.map (Equiv.refl Bool).invFun U))
    ((Polynomial.X + Polynomial.C 1).eval (delimit X ++ U).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList sndTM (delimit X ++ U) = mkSndCfg (some ()) (delimit X ++ U) := rfl
  have hhalt : mkSndCfg none U = haltList sndTM U := rfl
  refine ⟨⟨X.length + 1, by rw [hinit, Option.map_some, ← hhalt]; exact snd_eval X U⟩, ?_⟩
  simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  omega

private def pushFoldrStmt (zs : List Bool) :
    TM2.Stmt (fun _ : Unit => Bool) (Fin 2) (Option Bool) :=
  zs.foldr (fun b q => .push () (fun _ => b) q) .halt

private lemma stepAux_pushFoldr (zs : List Bool) (S : Unit → List Bool) :
    TM2.stepAux (pushFoldrStmt zs) none S = ⟨none, none, fun _ => zs.reverse ++ S ()⟩ := by
  induction zs generalizing S with
  | nil =>
    simp only [pushFoldrStmt, List.foldr_nil, TM2.stepAux, List.reverse_nil, List.nil_append]
  | cons b zs ih =>
    rw [pushFoldrStmt, List.foldr_cons]
    change TM2.stepAux (.push () (fun _ => b) (pushFoldrStmt zs)) none S = _
    rw [TM2.stepAux, ih]
    simp only [Function.update_self, List.reverse_cons, List.append_assoc, List.singleton_append]

private abbrev constTM (w : List Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop () (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 0)))
          (.goto (fun _ => 1)))
    | 1 => pushFoldrStmt w.reverse

private abbrev mkConstCfg (w : List Bool) (l : Option (Fin 2)) (s : List Bool) : (constTM w).Cfg :=
  ⟨l, none, fun _ => s⟩

private lemma constTM_drain (w xs : List Bool) :
    (flip bind (constTM w).step)^[xs.length + 1] (some (mkConstCfg w (some 0) xs)) =
      some (mkConstCfg w (some 1) []) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, zz01]
    change TM2.step (constTM w).m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [constTM, TM2.step, TM2.stepAux, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext u; cases u; rfl
  | cons b xs ih =>
    have hstep : (constTM w).step (mkConstCfg w (some 0) (b :: xs)) =
        some (mkConstCfg w (some 0) xs) := by
      change TM2.step (constTM w).m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [constTM, TM2.step, TM2.stepAux, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext u; cases u; rfl
    rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep, ih]

theorem isPolyTime_const {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (c : β) :
    IsPolyTime (fun _ : α => c) := by
  let W : List Bool := bitEncode c
  refine ⟨{
    tm := constTM W
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }⟩
  let L : List Bool := bitEncode x
  change TM2OutputsInTime (constTM W) (List.map (Equiv.refl Bool).invFun L)
    (some (List.map (Equiv.refl Bool).invFun W))
    ((Polynomial.X + Polynomial.C 2).eval L.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList (constTM W) L = mkConstCfg W (some 0) L := rfl
  have hhalt : mkConstCfg W none W = haltList (constTM W) W := rfl
  have hp0 := constTM_drain W L
  rw [← hinit] at hp0
  have hp1 : (flip bind (constTM W).step)^[1] (some (mkConstCfg W (some 1) [])) =
      some (haltList (constTM W) W) := by
    rw [Function.iterate_one, zz01]
    change some (TM2.stepAux (pushFoldrStmt W.reverse) none (fun _ => [])) = _
    rw [stepAux_pushFoldr, List.reverse_reverse, List.append_nil]
    exact congrArg some hhalt
  let eAll := EvalsTo.trans (constTM W).step _ _ _ ⟨L.length + 1, hp0⟩ ⟨1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private abbrev selectTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 5
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ _ => none)
        (.pop 0 (fun _ o => o)
          (.pop 0 (fun v _ => v)
            (.branch (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 1)))
              (.load (fun _ => none) (.goto (fun _ => 4))))))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 1)))))
          (.load (fun _ => none) (.goto (fun _ => 2))))
    | 2 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.load (fun _ => none) (.goto (fun _ => 2)))
          (.goto (fun _ => 3)))
    | 3 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 3))))
          .halt)
    | 4 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ _ => none) (.goto (fun _ => 4)))
          (.load (fun _ => none) .halt))

private abbrev mkSelCfg (l : Option (Fin 5)) (s0 s1 : List Bool) : selectTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma sel_p1 (xs rest acc : List Bool) :
    (flip bind selectTM.step)^[xs.length + 1]
      (some (mkSelCfg (some 1) (delimit xs ++ rest) acc)) =
      some (mkSelCfg (some 2) rest (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, zz01]
    change TM2.step selectTM.m ⟨some 1, none, _⟩ = some ⟨some 2, none, _⟩
    simp only [selectTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : selectTM.step (mkSelCfg (some 1) (delimit (b :: xs) ++ rest) acc) =
        some (mkSelCfg (some 1) (delimit xs ++ rest) (b :: acc)) := by
      change TM2.step selectTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [selectTM, delimit, List.cons_append, TM2.step, TM2.stepAux, ↓reduceIte,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma sel_p2 (rest s1 : List Bool) :
    (flip bind selectTM.step)^[rest.length + 1] (some (mkSelCfg (some 2) rest s1)) =
      some (mkSelCfg (some 3) [] s1) := by
  induction rest with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, zz01]
    change TM2.step selectTM.m ⟨some 2, none, _⟩ = some ⟨some 3, none, _⟩
    simp only [selectTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b rest ih =>
    have hstep : selectTM.step (mkSelCfg (some 2) (b :: rest) s1) =
        some (mkSelCfg (some 2) rest s1) := by
      change TM2.step selectTM.m ⟨some 2, none, _⟩ = some ⟨some 2, none, _⟩
      simp only [selectTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep, ih]

private lemma sel_p3 (zs acc : List Bool) :
    (flip bind selectTM.step)^[zs.length + 1] (some (mkSelCfg (some 3) acc zs)) =
      some (mkSelCfg none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, zz01]
    change TM2.step selectTM.m ⟨some 3, none, _⟩ = some ⟨none, none, _⟩
    simp only [selectTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : selectTM.step (mkSelCfg (some 3) acc (b :: zs)) =
        some (mkSelCfg (some 3) (b :: acc) zs) := by
      change TM2.step selectTM.m ⟨some 3, none, _⟩ = some ⟨some 3, none, _⟩
      simp only [selectTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma sel_p4 (xs u : List Bool) :
    (flip bind selectTM.step)^[xs.length + 1] (some (mkSelCfg (some 4) (delimit xs ++ u) [])) =
      some (mkSelCfg none u []) := by
  induction xs with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, zz01]
    change TM2.step selectTM.m ⟨some 4, none, _⟩ = some ⟨none, none, _⟩
    simp only [selectTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_false, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : selectTM.step (mkSelCfg (some 4) (delimit (b :: xs) ++ u) []) =
        some (mkSelCfg (some 4) (delimit xs ++ u) []) := by
      change TM2.step selectTM.m ⟨some 4, none, _⟩ = some ⟨some 4, none, _⟩
      simp only [selectTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        ↓reduceIte, List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep, ih]

theorem isPolyTime_select {β : Type} [BitstringEncoding β] :
    IsPolyTime (fun p : Bool × (β × β) => if p.1 then p.2.1 else p.2.2) := by
  refine ⟨{
    tm := selectTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 4
    outputsFun := fun p => ?_
  }⟩
  rcases p with ⟨b, u, v⟩
  let U : List Bool := bitEncode u
  let V : List Bool := bitEncode v
  let inp : List Bool := true :: b :: false :: (delimit U ++ V)
  change TM2OutputsInTime selectTM (List.map (Equiv.refl Bool).invFun inp)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode (if b then u else v))))
    ((Polynomial.X + Polynomial.C 4).eval inp.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList selectTM inp = mkSelCfg (some 0) inp [] := rfl
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hhalt : mkSelCfg none V [] = haltList selectTM V := rfl
    have hp0 : (flip bind selectTM.step)^[1] (some (mkSelCfg (some 0) inp [])) =
        some (mkSelCfg (some 4) (delimit U ++ V) []) := by
      rw [Function.iterate_one, zz01]
      change TM2.step selectTM.m ⟨some 0, none, _⟩ = some ⟨some 4, none, _⟩
      simp only [selectTM, inp, TM2.step, TM2.stepAux, Function.update_self, ↓reduceIte,
        List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_false, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [← hinit] at hp0
    have hp4 := sel_p4 U V
    rw [hhalt] at hp4
    let eAll := EvalsTo.trans selectTM.step _ _ _ ⟨1, hp0⟩ ⟨U.length + 1, hp4⟩
    refine ⟨eAll, ?_⟩
    dsimp only [eAll, EvalsTo.trans]
    simp only [inp, List.length_cons, List.length_append, length_delimit, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
    omega
  · simp only [↓reduceIte]
    have hhalt : mkSelCfg none U [] = haltList selectTM U := rfl
    have hp0 : (flip bind selectTM.step)^[1] (some (mkSelCfg (some 0) inp [])) =
        some (mkSelCfg (some 1) (delimit U ++ V) []) := by
      rw [Function.iterate_one, zz01]
      change TM2.step selectTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [selectTM, inp, TM2.step, TM2.stepAux, Function.update_self, ↓reduceIte,
        List.head?_cons, List.tail_cons, Option.getD_some, Bool.cond_true, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [← hinit] at hp0
    have hp1 := sel_p1 U V []
    rw [List.append_nil] at hp1
    have hp2 := sel_p2 V U.reverse
    have hp3 := sel_p3 U.reverse []
    rw [List.reverse_reverse, List.append_nil, hhalt] at hp3
    let e01 := EvalsTo.trans selectTM.step _ _ _ ⟨1, hp0⟩ ⟨U.length + 1, hp1⟩
    let e23 := EvalsTo.trans selectTM.step _ _ _ ⟨V.length + 1, hp2⟩ ⟨U.reverse.length + 1, hp3⟩
    let eAll := EvalsTo.trans selectTM.step _ _ _ e01 e23
    refine ⟨eAll, ?_⟩
    dsimp only [eAll, e01, e23, EvalsTo.trans]
    simp only [inp, List.length_reverse, List.length_cons, List.length_append, length_delimit,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega

theorem isPolyTime_ite {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {c : α → Bool} {t e : α → β}
    (hc : IsPolyTime c) (ht : IsPolyTime t) (he : IsPolyTime e) :
    IsPolyTime (fun x => if c x then t x else e x) :=
  zz00 (zz02 hc (zz02 ht he)) isPolyTime_select

private abbrev singletonTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 1 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 0))))
          (.push 0 (fun _ => false) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.push 0 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => 1)))))
          .halt)

private abbrev mkSingCfg (l : Option (Fin 2)) (s0 s1 : List Bool) : singletonTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma sing_p0 (xs acc : List Bool) :
    (flip bind singletonTM.step)^[xs.length + 1] (some (mkSingCfg (some 0) xs acc)) =
      some (mkSingCfg (some 1) [false] (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, zz01]
    change TM2.step singletonTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [singletonTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : singletonTM.step (mkSingCfg (some 0) (b :: xs) acc) =
        some (mkSingCfg (some 0) xs (b :: acc)) := by
      change TM2.step singletonTM.m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [singletonTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons,
        Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some, Option.some.injEq,
        TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma sing_p1 (rs acc : List Bool) :
    (flip bind singletonTM.step)^[rs.length + 1] (some (mkSingCfg (some 1) acc rs)) =
      some (mkSingCfg none (delimitRevAux rs acc) []) := by
  induction rs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, zz01]
    change TM2.step singletonTM.m ⟨some 1, none, _⟩ = some ⟨none, none, _⟩
    simp only [singletonTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, delimitRevAux,
      Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b rs ih =>
    have hstep : singletonTM.step (mkSingCfg (some 1) acc (b :: rs)) =
        some (mkSingCfg (some 1) (true :: b :: acc) rs) := by
      change TM2.step singletonTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [singletonTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep, ih, delimitRevAux]

theorem isPolyTime_singleton {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun x : α => [x]) := by
  refine ⟨{
    tm := singletonTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun x => ?_
  }⟩
  let X : List Bool := bitEncode x
  change TM2OutputsInTime singletonTM (List.map (Equiv.refl Bool).invFun X)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode [x])))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval X.length)
  rw [bitEncode_singleton]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList singletonTM X = mkSingCfg (some 0) X [] := rfl
  have hhalt : mkSingCfg none (delimit X) [] = haltList singletonTM (delimit X) := rfl
  have hp0 := sing_p0 X []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := sing_p1 X.reverse [false]
  rw [delimitRevAux_reverse, List.append_nil, hhalt] at hp1
  let eAll := EvalsTo.trans singletonTM.step _ _ _ ⟨X.length + 1, hp0⟩ ⟨X.reverse.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [List.length_reverse, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  omega

private abbrev appendTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.getD false)
          (.pop 0 (fun _ o => o)
            (.push 1 (fun v => v.getD false)
              (.load (fun _ => none) (.goto (fun _ => 0)))))
          (.load (fun _ => none) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.push 0 (fun v => v.getD false)
            (.load (fun _ => none) (.goto (fun _ => 1))))
          .halt)

private abbrev mkAppCfg (l : Option (Fin 2)) (s0 s1 : List Bool) : appendTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma app_p0 (xs rest acc : List Bool) :
    (flip bind appendTM.step)^[xs.length + 1]
      (some (mkAppCfg (some 0) (delimit xs ++ rest) acc)) =
      some (mkAppCfg (some 1) rest (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, zz01]
    change TM2.step appendTM.m ⟨some 0, none, _⟩ = some ⟨some 1, none, _⟩
    simp only [appendTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : appendTM.step (mkAppCfg (some 0) (delimit (b :: xs) ++ rest) acc) =
        some (mkAppCfg (some 0) (delimit xs ++ rest) (b :: acc)) := by
      change TM2.step appendTM.m ⟨some 0, none, _⟩ = some ⟨some 0, none, _⟩
      simp only [appendTM, delimit, List.cons_append, TM2.step, TM2.stepAux, ↓reduceIte,
        List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons, Function.update_self,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma app_p1 (zs acc : List Bool) :
    (flip bind appendTM.step)^[zs.length + 1] (some (mkAppCfg (some 1) acc zs)) =
      some (mkAppCfg none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, zz01]
    change TM2.step appendTM.m ⟨some 1, none, _⟩ = some ⟨none, none, _⟩
    simp only [appendTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : appendTM.step (mkAppCfg (some 1) acc (b :: zs)) =
        some (mkAppCfg (some 1) (b :: acc) zs) := by
      change TM2.step appendTM.m ⟨some 1, none, _⟩ = some ⟨some 1, none, _⟩
      simp only [appendTM, TM2.step, TM2.stepAux, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

theorem isPolyTime_append {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun p : List α × List α => p.1 ++ p.2) := by
  refine ⟨{
    tm := appendTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => ?_
  }⟩
  let X : List Bool := bitEncode p.1
  let Y : List Bool := bitEncode p.2
  change TM2OutputsInTime appendTM (List.map (Equiv.refl Bool).invFun (delimit X ++ Y))
    (some (List.map (Equiv.refl Bool).invFun (bitEncode (p.1 ++ p.2))))
    ((Polynomial.X + Polynomial.C 2).eval (delimit X ++ Y).length)
  rw [bitEncode_append]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList appendTM (delimit X ++ Y) = mkAppCfg (some 0) (delimit X ++ Y) [] := rfl
  have hhalt : mkAppCfg none (X ++ Y) [] = haltList appendTM (X ++ Y) := rfl
  have hp0 := app_p0 X Y []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := app_p1 X.reverse Y
  rw [List.reverse_reverse, hhalt] at hp1
  let eAll := EvalsTo.trans appendTM.step _ _ _ ⟨X.length + 1, hp0⟩ ⟨X.reverse.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]
  omega

private structure FoldData where
  tmI : FinTM2
  tmS : FinTM2
  inI : tmI.Γ tmI.k₀ ≃ Bool
  outI : tmI.Γ tmI.k₁ ≃ Bool
  inS : tmS.Γ tmS.k₀ ≃ Bool
  outS : tmS.Γ tmS.k₁ ≃ Bool

private abbrev FoldData.FK (C : FoldData) : Type := Fin 5 ⊕ C.tmI.K ⊕ C.tmS.K
private abbrev FoldData.FΛ (C : FoldData) : Type := Fin 12 ⊕ C.tmI.Λ ⊕ C.tmS.Λ
private abbrev FoldData.Fσ (C : FoldData) : Type := Option Bool × C.tmI.σ × C.tmS.σ

private abbrev FoldData.fΓ (C : FoldData) : C.FK → Type
  | Sum.inl _ => Bool
  | Sum.inr (Sum.inl ki) => C.tmI.Γ ki
  | Sum.inr (Sum.inr ks) => C.tmS.Γ ks

private def FoldData.liftI (C : FoldData) (next : C.FΛ) :
    TM2.Stmt C.tmI.Γ C.tmI.Λ C.tmI.σ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | .push k f q => .push (Sum.inr (Sum.inl k)) (fun v => f v.2.1) (C.liftI next q)
  | .peek k f q => .peek (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftI next q)
  | .pop k f q => .pop (Sum.inr (Sum.inl k)) (fun v o => (v.1, f v.2.1 o, v.2.2)) (C.liftI next q)
  | .load a q => .load (fun v => (v.1, a v.2.1, v.2.2)) (C.liftI next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.1) (C.liftI next q₁) (C.liftI next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inl (l v.2.1)))
  | .halt => .goto (fun _ => next)

private def FoldData.liftS (C : FoldData) (next : C.FΛ) :
    TM2.Stmt C.tmS.Γ C.tmS.Λ C.tmS.σ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | .push k f q => .push (Sum.inr (Sum.inr k)) (fun v => f v.2.2) (C.liftS next q)
  | .peek k f q => .peek (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftS next q)
  | .pop k f q => .pop (Sum.inr (Sum.inr k)) (fun v o => (v.1, v.2.1, f v.2.2 o)) (C.liftS next q)
  | .load a q => .load (fun v => (v.1, v.2.1, a v.2.2)) (C.liftS next q)
  | .branch p q₁ q₂ => .branch (fun v => p v.2.2) (C.liftS next q₁) (C.liftS next q₂)
  | .goto l => .goto (fun v => Sum.inr (Sum.inr (l v.2.2)))
  | .halt => .goto (fun _ => next)

private def FoldData.fStmt (C : FoldData) : C.FΛ → TM2.Stmt C.fΓ C.FΛ C.Fσ
  | Sum.inl 0 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.getD false)
        (.pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
          (.push (Sum.inl 1) (fun v => v.1.getD false)
            (.push (Sum.inl 4) (fun v => v.1.getD false)
              (.load (fun v => (none, v.2.1, v.2.2))
                (.goto (fun _ => Sum.inl 0))))))
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 1))))
  | Sum.inl 1 =>
    .pop (Sum.inl 4) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inl C.tmI.k₀)) (fun v => C.inI.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 1))))
        (.goto (fun _ => Sum.inr (Sum.inl C.tmI.main))))
  | Sum.inl 2 =>
    .pop (Sum.inr (Sum.inl C.tmI.k₁)) (fun v o => (o.map C.outI.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 2) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 2))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 3 =>
    .peek (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.load (fun v => (none, v.2.1, v.2.2)) (.goto (fun _ => Sum.inl 4)))
        (.load (fun v => (none, v.2.1, v.2.2)) (.goto (fun _ => Sum.inl 10))))
  | Sum.inl 4 =>
    .pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.getD false)
        (.pop (Sum.inl 0) (fun v o => (o, v.2.1, v.2.2))
          (.push (Sum.inl 3) (fun v => v.1.getD false)
            (.load (fun v => (none, v.2.1, v.2.2))
              (.goto (fun _ => Sum.inl 4)))))
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 5))))
  | Sum.inl 5 =>
    .pop (Sum.inl 3) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 5))))
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun false)
          (.goto (fun _ => Sum.inl 6))))
  | Sum.inl 6 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
            (.load (fun v => (none, v.2.1, v.2.2))
              (.goto (fun _ => Sum.inl 6)))))
        (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun false)
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
            (.goto (fun _ => Sum.inl 7)))))
  | Sum.inl 7 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 4) (fun v => v.1.getD false)
          (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun v => C.inS.invFun (v.1.getD false))
            (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
              (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
                (.push (Sum.inr (Sum.inr C.tmS.k₀)) (fun _ => C.inS.invFun true)
                  (.load (fun v => (none, v.2.1, v.2.2))
                    (.goto (fun _ => Sum.inl 7))))))))
        (.goto (fun _ => Sum.inl 8)))
  | Sum.inl 8 =>
    .pop (Sum.inl 4) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 1) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 8))))
        (.goto (fun _ => Sum.inr (Sum.inr C.tmS.main))))
  | Sum.inl 9 =>
    .pop (Sum.inr (Sum.inr C.tmS.k₁)) (fun v o => (o.map C.outS.toFun, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 2) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 9))))
        (.goto (fun _ => Sum.inl 3)))
  | Sum.inl 10 =>
    .pop (Sum.inl 1) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.load (fun v => (none, v.2.1, v.2.2))
          (.goto (fun _ => Sum.inl 10)))
        (.goto (fun _ => Sum.inl 11)))
  | Sum.inl 11 =>
    .pop (Sum.inl 2) (fun v o => (o, v.2.1, v.2.2))
      (.branch (fun v => v.1.isSome)
        (.push (Sum.inl 0) (fun v => v.1.getD false)
          (.load (fun v => (none, v.2.1, v.2.2))
            (.goto (fun _ => Sum.inl 11))))
        .halt)
  | Sum.inr (Sum.inl li) => C.liftI (Sum.inl 2) (C.tmI.m li)
  | Sum.inr (Sum.inr ls) => C.liftS (Sum.inl 9) (C.tmS.m ls)

private abbrev FoldData.fTM (C : FoldData) : FinTM2 where
  K := C.FK
  k₀ := Sum.inl 0
  k₁ := Sum.inl 0
  Γ := C.fΓ
  Λ := C.FΛ
  main := Sum.inl 0
  σ := C.Fσ
  initialState := (none, C.tmI.initialState, C.tmS.initialState)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := C.fStmt

private abbrev FoldData.mkCfg (C : FoldData) (l : Option C.FΛ) (v : C.Fσ)
    (S : ∀ k : C.FK, List (C.fΓ k)) : C.fTM.Cfg :=
  ⟨l, v, S⟩

private abbrev FoldData.initVar (C : FoldData) : C.Fσ :=
  (none, C.tmI.initialState, C.tmS.initialState)

@[simp]
private def FoldData.mergeI (C : FoldData)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (Si : ∀ ki, List (C.tmI.Γ ki)) : ∀ k : C.FK, List (C.fΓ k)
  | Sum.inr (Sum.inl ki) => Si ki
  | other => baseStk other

private def FoldData.embedI (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (c : C.tmI.Cfg) : C.fTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some li => some (Sum.inr (Sum.inl li))
      | none => some next)
    (v1, c.var, v3)
    (C.mergeI baseStk c.stk)

private lemma fold_stepAux_liftI (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (q : TM2.Stmt C.tmI.Γ C.tmI.Λ C.tmI.σ) (vi : C.tmI.σ) (Si : ∀ ki, List (C.tmI.Γ ki)) :
    TM2.stepAux (C.liftI next q) (v1, vi, v3) (C.mergeI baseStk Si) =
      C.embedI next v1 v3 baseStk (TM2.stepAux q vi Si) := by
  induction q generalizing vi Si with
  | push ki f q ih =>
    simp only [FoldData.liftI, TM2.stepAux]
    have hupd : Function.update (C.mergeI baseStk Si) (Sum.inr (Sum.inl ki))
        (f vi :: C.mergeI baseStk Si (Sum.inr (Sum.inl ki))) =
        C.mergeI baseStk (Function.update Si ki (f vi :: Si ki)) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = ki
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih vi _
  | peek _ _ _ ih => simp only [FoldData.liftI, TM2.stepAux, FoldData.mergeI]; exact ih _ Si
  | pop ki f q ih =>
    simp only [FoldData.liftI, TM2.stepAux]
    have hupd : Function.update (C.mergeI baseStk Si) (Sum.inr (Sum.inl ki))
        (C.mergeI baseStk Si (Sum.inr (Sum.inl ki))).tail =
        C.mergeI baseStk (Function.update Si ki (Si ki).tail) := by
      funext k; rcases k with (_ | k' | _)
      · simp
      · by_cases hk : k' = ki
        · subst hk; simp
        · simp [hk]
      · simp
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [FoldData.liftI, TM2.stepAux]; exact ih _ Si
  | branch p _ _ ih₁ ih₂ =>
    simp only [FoldData.liftI, TM2.stepAux]
    cases p vi
    · simp only [Bool.cond_false]; exact ih₂ vi Si
    · simp only [Bool.cond_true]; exact ih₁ vi Si
  | goto _ => rfl
  | halt => rfl

private lemma fold_sim_tmI (C : FoldData) (v1 : Option Bool) (v3 : C.tmS.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (s : ℕ) (c c' : C.tmI.Cfg)
    (heval : (flip bind C.tmI.step)^[s] (some c) = some c') :
    (flip bind C.fTM.step)^[s] (some (C.embedI (Sum.inl 2) v1 v3 baseStk c)) =
      some (C.embedI (Sum.inl 2) v1 v3 baseStk c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, zz01] at heval ⊢
    rcases c with ⟨_ | li, vi, Si⟩
    · change (flip bind C.tmI.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmI.step)^[s] (some (TM2.stepAux (C.tmI.m li) vi Si)) = some c' at heval
      have hstep : C.fTM.step (C.embedI (Sum.inl 2) v1 v3 baseStk ⟨some li, vi, Si⟩) =
          some (C.embedI (Sum.inl 2) v1 v3 baseStk (TM2.stepAux (C.tmI.m li) vi Si)) :=
        congrArg some (fold_stepAux_liftI C (Sum.inl 2) v1 v3 baseStk (C.tmI.m li) vi Si)
      rw [hstep]; exact ih _ heval

@[simp]
private def FoldData.mergeS (C : FoldData)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (Ss : ∀ ks, List (C.tmS.Γ ks)) : ∀ k : C.FK, List (C.fΓ k)
  | Sum.inr (Sum.inr ks) => Ss ks
  | other => baseStk other

private def FoldData.embedS (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (c : C.tmS.Cfg) : C.fTM.Cfg :=
  C.mkCfg
    (match c.l with
      | some ls => some (Sum.inr (Sum.inr ls))
      | none => some next)
    (v1, v2, c.var)
    (C.mergeS baseStk c.stk)

private lemma fold_stepAux_liftS (C : FoldData) (next : C.FΛ) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k))
    (q : TM2.Stmt C.tmS.Γ C.tmS.Λ C.tmS.σ) (vs : C.tmS.σ) (Ss : ∀ ks, List (C.tmS.Γ ks)) :
    TM2.stepAux (C.liftS next q) (v1, v2, vs) (C.mergeS baseStk Ss) =
      C.embedS next v1 v2 baseStk (TM2.stepAux q vs Ss) := by
  induction q generalizing vs Ss with
  | push ks f q ih =>
    simp only [FoldData.liftS, TM2.stepAux]
    have hupd : Function.update (C.mergeS baseStk Ss) (Sum.inr (Sum.inr ks))
        (f vs :: C.mergeS baseStk Ss (Sum.inr (Sum.inr ks))) =
        C.mergeS baseStk (Function.update Ss ks (f vs :: Ss ks)) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = ks
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih vs _
  | peek _ _ _ ih => simp only [FoldData.liftS, TM2.stepAux, FoldData.mergeS]; exact ih _ Ss
  | pop ks f q ih =>
    simp only [FoldData.liftS, TM2.stepAux]
    have hupd : Function.update (C.mergeS baseStk Ss) (Sum.inr (Sum.inr ks))
        (C.mergeS baseStk Ss (Sum.inr (Sum.inr ks))).tail =
        C.mergeS baseStk (Function.update Ss ks (Ss ks).tail) := by
      funext k; rcases k with (_ | _ | k')
      · simp
      · simp
      · by_cases hk : k' = ks
        · subst hk; simp
        · simp [hk]
    rw [hupd]; exact ih _ _
  | load _ _ ih => simp only [FoldData.liftS, TM2.stepAux]; exact ih _ Ss
  | branch p _ _ ih₁ ih₂ =>
    simp only [FoldData.liftS, TM2.stepAux]
    cases p vs
    · simp only [Bool.cond_false]; exact ih₂ vs Ss
    · simp only [Bool.cond_true]; exact ih₁ vs Ss
  | goto _ => rfl
  | halt => rfl

private lemma fold_sim_tmS (C : FoldData) (v1 : Option Bool) (v2 : C.tmI.σ)
    (baseStk : ∀ k : C.FK, List (C.fΓ k)) (s : ℕ) (c c' : C.tmS.Cfg)
    (heval : (flip bind C.tmS.step)^[s] (some c) = some c') :
    (flip bind C.fTM.step)^[s] (some (C.embedS (Sum.inl 9) v1 v2 baseStk c)) =
      some (C.embedS (Sum.inl 9) v1 v2 baseStk c') := by
  induction s generalizing c with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at heval ⊢
    rw [heval]
  | succ s ih =>
    rw [Function.iterate_succ_apply, zz01] at heval ⊢
    rcases c with ⟨_ | ls, vs, Ss⟩
    · change (flip bind C.tmS.step)^[s] none = some c' at heval
      rw [iterate_bind_none] at heval; cases heval
    · change (flip bind C.tmS.step)^[s] (some (TM2.stepAux (C.tmS.m ls) vs Ss)) = some c' at heval
      have hstep : C.fTM.step (C.embedS (Sum.inl 9) v1 v2 baseStk ⟨some ls, vs, Ss⟩) =
          some (C.embedS (Sum.inl 9) v1 v2 baseStk (TM2.stepAux (C.tmS.m ls) vs Ss)) :=
        congrArg some (fold_stepAux_liftS C (Sum.inl 9) v1 v2 baseStk (C.tmS.m ls) vs Ss)
      rw [hstep]; exact ih _ heval

@[simp]
private def FoldData.loopStk (C : FoldData) (A rem B : List Bool) :
    ∀ k : C.FK, List (C.fΓ k)
  | Sum.inl 0 => rem
  | Sum.inl 1 => A.reverse
  | Sum.inl 2 => B.reverse
  | _ => []

private abbrev FoldData.loopCfg (C : FoldData) (A rem B : List Bool) : C.fTM.Cfg :=
  C.mkCfg (some (Sum.inl 3)) C.initVar (C.loopStk A rem B)

private lemma fold_p0 (C : FoldData) (xs rest : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h0 : S (Sum.inl 0) = delimit xs ++ rest) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[xs.length + 1] (some (C.mkCfg (some (Sum.inl 0)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S₁) ∧
      S₁ (Sum.inl 0) = rest ∧
      S₁ (Sum.inl 1) = xs.reverse ++ S (Sum.inl 1) ∧
      S₁ (Sum.inl 4) = xs.reverse ++ S (Sum.inl 4) ∧
      ∀ k, k ≠ Sum.inl 0 → k ≠ Sum.inl 1 → k ≠ Sum.inl 4 → S₁ k = S k := by
  induction xs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 0) rest, ?_, by simp, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, zz01]
      change TM2.step C.fStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, Function.update S (Sum.inl 0) rest⟩
      simp [FoldData.fStmt, h0, delimit]
    · intro k hk0 _ _
      exact Function.update_of_ne hk0 _ _
  | cons b xs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) :=
      Function.update
        (Function.update
          (Function.update S (Sum.inl 0) (delimit xs ++ rest))
          (Sum.inl 1) (b :: S (Sum.inl 1)))
        (Sum.inl 4) (b :: S (Sum.inl 4))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 0)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 0)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 0), C.initVar, S⟩ =
        some ⟨some (Sum.inl 0), C.initVar, S'⟩
      simp [FoldData.fStmt, h0, delimit, S']
    obtain ⟨S₁, heval, h10, h11, h14, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h10, ?_, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep]; exact heval
    · rw [h11, show S' (Sum.inl 1) = b :: S (Sum.inl 1) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · rw [h14, show S' (Sum.inl 4) = b :: S (Sum.inl 4) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk0 hk1 hk4
      rw [h1other k hk0 hk1 hk4]
      simp [S', Function.update_of_ne hk4, Function.update_of_ne hk1, Function.update_of_ne hk0]

private lemma fold_p1 (C : FoldData) (ys : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h4 : S (Sum.inl 4) = ys) :
    ∃ S₂ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ys.length + 1] (some (C.mkCfg (some (Sum.inl 1)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inr (Sum.inl C.tmI.main))) C.initVar S₂) ∧
      S₂ (Sum.inl 4) = [] ∧
      S₂ (Sum.inr (Sum.inl C.tmI.k₀)) =
        ys.reverse.map C.inI.invFun ++ S (Sum.inr (Sum.inl C.tmI.k₀)) ∧
      ∀ k, k ≠ Sum.inl 4 → k ≠ Sum.inr (Sum.inl C.tmI.k₀) → S₂ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 4) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, zz01]
      change TM2.step C.fStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inr (Sum.inl C.tmI.main)), C.initVar, Function.update S (Sum.inl 4) []⟩
      simp [FoldData.fStmt, h4]
    · intro k hk4 _; exact Function.update_of_ne hk4 _ _
  | cons b ys ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 4) ys)
      (Sum.inr (Sum.inl C.tmI.k₀))
      (C.inI.invFun b :: S (Sum.inr (Sum.inl C.tmI.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 1)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 1)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 1), C.initVar, S⟩ =
        some ⟨some (Sum.inl 1), C.initVar, S'⟩
      simp [FoldData.fStmt, h4, S']
    obtain ⟨S₂, heval, h24, h2ki, h2other⟩ := ih S' (by simp [S'])
    have hS'ki : S' (Sum.inr (Sum.inl C.tmI.k₀)) =
        C.inI.invFun b :: S (Sum.inr (Sum.inl C.tmI.k₀)) := by simp [S']
    refine ⟨S₂, ?_, h24, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep]; exact heval
    · rw [h2ki, hS'ki, List.reverse_cons,
        List.map_append, List.append_assoc, List.map_singleton, List.singleton_append]
    · intro k hk4 hki
      rw [h2other k hk4 hki]
      simp [S', Function.update_of_ne hki, Function.update_of_ne hk4]

private lemma fold_p2 (C : FoldData) (ws : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hw : S (Sum.inr (Sum.inl C.tmI.k₁)) = ws.map C.outI.invFun) :
    ∃ S₃ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ws.length + 1] (some (C.mkCfg (some (Sum.inl 2)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 3)) C.initVar S₃) ∧
      S₃ (Sum.inr (Sum.inl C.tmI.k₁)) = [] ∧
      S₃ (Sum.inl 2) = ws.reverse ++ S (Sum.inl 2) ∧
      ∀ k, k ≠ Sum.inr (Sum.inl C.tmI.k₁) → k ≠ Sum.inl 2 → S₃ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr (Sum.inl C.tmI.k₁)) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, zz01]
      change TM2.step C.fStmt ⟨some (Sum.inl 2), C.initVar, S⟩ =
        some ⟨some (Sum.inl 3), C.initVar, Function.update S (Sum.inr (Sum.inl C.tmI.k₁)) []⟩
      simp [FoldData.fStmt, hw]
    · intro k hki1 _; exact Function.update_of_ne hki1 _ _
  | cons b ws ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inr (Sum.inl C.tmI.k₁)) (ws.map C.outI.invFun))
      (Sum.inl 2) (b :: S (Sum.inl 2))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 2)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 2)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 2), C.initVar, S⟩ =
        some ⟨some (Sum.inl 2), C.initVar, S'⟩
      simp [FoldData.fStmt, hw, S']
    obtain ⟨S₃, heval, h3ki1, h32, h3other⟩ := ih S' (by simp [S'])
    refine ⟨S₃, ?_, h3ki1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep]; exact heval
    · rw [h32, show S' (Sum.inl 2) = b :: S (Sum.inl 2) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hki1 hk2
      rw [h3other k hki1 hk2]
      simp [S', Function.update_of_ne hk2, Function.update_of_ne hki1]

private lemma fold_p4 (C : FoldData) (gs rest : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h0 : S (Sum.inl 0) = delimit gs ++ rest) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[gs.length + 1] (some (C.mkCfg (some (Sum.inl 4)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 5)) C.initVar S₁) ∧
      S₁ (Sum.inl 0) = rest ∧
      S₁ (Sum.inl 3) = gs.reverse ++ S (Sum.inl 3) ∧
      ∀ k, k ≠ Sum.inl 0 → k ≠ Sum.inl 3 → S₁ k = S k := by
  induction gs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 0) rest, ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, zz01]
      change TM2.step C.fStmt ⟨some (Sum.inl 4), C.initVar, S⟩ =
        some ⟨some (Sum.inl 5), C.initVar, Function.update S (Sum.inl 0) rest⟩
      simp [FoldData.fStmt, h0, delimit]
    · intro k hk0 _; exact Function.update_of_ne hk0 _ _
  | cons b gs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 0) (delimit gs ++ rest))
      (Sum.inl 3) (b :: S (Sum.inl 3))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 4)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 4)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 4), C.initVar, S⟩ =
        some ⟨some (Sum.inl 4), C.initVar, S'⟩
      simp [FoldData.fStmt, h0, delimit, S']
    obtain ⟨S₁, heval, h10, h13, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h10, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep]; exact heval
    · rw [h13, show S' (Sum.inl 3) = b :: S (Sum.inl 3) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk0 hk3
      rw [h1other k hk0 hk3]
      simp [S', Function.update_of_ne hk3, Function.update_of_ne hk0]

private lemma fold_p5 (C : FoldData) (zs : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (hz : S (Sum.inl 3) = zs) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[zs.length + 1] (some (C.mkCfg (some (Sum.inl 5)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 6)) C.initVar S₁) ∧
      S₁ (Sum.inl 3) = [] ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₀)) =
        C.inS.invFun false :: (zs.reverse.map C.inS.invFun ++ S (Sum.inr (Sum.inr C.tmS.k₀))) ∧
      ∀ k, k ≠ Sum.inl 3 → k ≠ Sum.inr (Sum.inr C.tmS.k₀) → S₁ k = S k := by
  induction zs generalizing S with
  | nil =>
    let S₁ : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 3) [])
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun false :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    refine ⟨S₁, ?_, by simp [S₁], by simp [S₁], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, zz01]
      change TM2.step C.fStmt ⟨some (Sum.inl 5), C.initVar, S⟩ =
        some ⟨some (Sum.inl 6), C.initVar, S₁⟩
      simp [FoldData.fStmt, hz, S₁]
    · intro k hk3 hks0
      simp [S₁, Function.update_of_ne hks0, Function.update_of_ne hk3]
  | cons b zs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 3) zs)
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun b :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 5)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 5)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 5), C.initVar, S⟩ =
        some ⟨some (Sum.inl 5), C.initVar, S'⟩
      simp [FoldData.fStmt, hz, S']
    obtain ⟨S₁, heval, h13, h1ks0, h1other⟩ := ih S' (by simp [S'])
    have hS'ks : S' (Sum.inr (Sum.inr C.tmS.k₀)) =
        C.inS.invFun b :: S (Sum.inr (Sum.inr C.tmS.k₀)) := by simp [S']
    refine ⟨S₁, ?_, h13, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep]; exact heval
    · rw [h1ks0, hS'ks, List.reverse_cons,
        List.map_append, List.append_assoc, List.map_singleton, List.singleton_append]
    · intro k hk3 hks0
      rw [h1other k hk3 hks0]
      simp [S', Function.update_of_ne hks0, Function.update_of_ne hk3]

private lemma fold_p6 (C : FoldData) (rs acc : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hr : S (Sum.inl 2) = rs)
    (hacc : S (Sum.inr (Sum.inr C.tmS.k₀)) = acc.map C.inS.invFun) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[rs.length + 1] (some (C.mkCfg (some (Sum.inl 6)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 7)) C.initVar S₁) ∧
      S₁ (Sum.inl 2) = [] ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₀)) =
        (true :: false :: delimitRevAux rs acc).map C.inS.invFun ∧
      ∀ k, k ≠ Sum.inl 2 → k ≠ Sum.inr (Sum.inr C.tmS.k₀) → S₁ k = S k := by
  induction rs generalizing acc S with
  | nil =>
    let S₁ : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 2) [])
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun true :: C.inS.invFun false :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    refine ⟨S₁, ?_, by simp [S₁], by simp [S₁, delimitRevAux, hacc], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, zz01]
      change TM2.step C.fStmt ⟨some (Sum.inl 6), C.initVar, S⟩ =
        some ⟨some (Sum.inl 7), C.initVar, S₁⟩
      simp [FoldData.fStmt, hr, S₁]
    · intro k hk2 hks0
      simp [S₁, Function.update_of_ne hks0, Function.update_of_ne hk2]
  | cons b rs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 2) rs)
      (Sum.inr (Sum.inr C.tmS.k₀))
      (C.inS.invFun true :: C.inS.invFun b :: S (Sum.inr (Sum.inr C.tmS.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 6)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 6)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 6), C.initVar, S⟩ =
        some ⟨some (Sum.inl 6), C.initVar, S'⟩
      simp [FoldData.fStmt, hr, S']
    obtain ⟨S₁, heval, h12, h1ks0, h1other⟩ :=
      ih (true :: b :: acc) S' (by simp [S']) (by simp [S', hacc])
    refine ⟨S₁, ?_, h12, h1ks0, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep]; exact heval
    · intro k hk2 hks0
      rw [h1other k hk2 hks0]
      simp [S', Function.update_of_ne hks0, Function.update_of_ne hk2]

private lemma fold_p7 (C : FoldData) (rs acc : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hr : S (Sum.inl 1) = rs)
    (hacc : S (Sum.inr (Sum.inr C.tmS.k₀)) = acc.map C.inS.invFun) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[rs.length + 1] (some (C.mkCfg (some (Sum.inl 7)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 8)) C.initVar S₁) ∧
      S₁ (Sum.inl 1) = [] ∧
      S₁ (Sum.inl 4) = rs.reverse ++ S (Sum.inl 4) ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₀)) = (delimit2RevAux rs acc).map C.inS.invFun ∧
      ∀ k, k ≠ Sum.inl 1 → k ≠ Sum.inl 4 → k ≠ Sum.inr (Sum.inr C.tmS.k₀) → S₁ k = S k := by
  induction rs generalizing acc S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 1) [], ?_, by simp, by simp,
      by simp [delimit2RevAux, hacc], ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, zz01]
      change TM2.step C.fStmt ⟨some (Sum.inl 7), C.initVar, S⟩ =
        some ⟨some (Sum.inl 8), C.initVar, Function.update S (Sum.inl 1) []⟩
      simp [FoldData.fStmt, hr]
    · intro k hk1 _ _; exact Function.update_of_ne hk1 _ _
  | cons b rs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) :=
      Function.update
        (Function.update
          (Function.update S (Sum.inl 1) rs)
          (Sum.inl 4) (b :: S (Sum.inl 4)))
        (Sum.inr (Sum.inr C.tmS.k₀))
        (C.inS.invFun true :: C.inS.invFun true :: C.inS.invFun true :: C.inS.invFun b ::
          S (Sum.inr (Sum.inr C.tmS.k₀)))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 7)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 7)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 7), C.initVar, S⟩ =
        some ⟨some (Sum.inl 7), C.initVar, S'⟩
      simp [FoldData.fStmt, hr, S']
    obtain ⟨S₁, heval, h11, h14, h1ks0, h1other⟩ :=
      ih (true :: true :: true :: b :: acc) S' (by simp [S']) (by simp [S', hacc])
    refine ⟨S₁, ?_, h11, ?_, h1ks0, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep]; exact heval
    · rw [h14, show S' (Sum.inl 4) = b :: S (Sum.inl 4) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk1 hk4 hks0
      rw [h1other k hk1 hk4 hks0]
      simp [S', Function.update_of_ne hks0, Function.update_of_ne hk4, Function.update_of_ne hk1]

private lemma fold_p8 (C : FoldData) (ys : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h4 : S (Sum.inl 4) = ys) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ys.length + 1] (some (C.mkCfg (some (Sum.inl 8)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inr (Sum.inr C.tmS.main))) C.initVar S₁) ∧
      S₁ (Sum.inl 4) = [] ∧
      S₁ (Sum.inl 1) = ys.reverse ++ S (Sum.inl 1) ∧
      ∀ k, k ≠ Sum.inl 4 → k ≠ Sum.inl 1 → S₁ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 4) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, zz01]
      change TM2.step C.fStmt ⟨some (Sum.inl 8), C.initVar, S⟩ =
        some ⟨some (Sum.inr (Sum.inr C.tmS.main)), C.initVar, Function.update S (Sum.inl 4) []⟩
      simp [FoldData.fStmt, h4]
    · intro k hk4 _; exact Function.update_of_ne hk4 _ _
  | cons b ys ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 4) ys)
      (Sum.inl 1) (b :: S (Sum.inl 1))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 8)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 8)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 8), C.initVar, S⟩ =
        some ⟨some (Sum.inl 8), C.initVar, S'⟩
      simp [FoldData.fStmt, h4, S']
    obtain ⟨S₁, heval, h14, h11, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h14, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep]; exact heval
    · rw [h11, show S' (Sum.inl 1) = b :: S (Sum.inl 1) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk4 hk1
      rw [h1other k hk4 hk1]
      simp [S', Function.update_of_ne hk1, Function.update_of_ne hk4]

private lemma fold_p9 (C : FoldData) (ws : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k))
    (hw : S (Sum.inr (Sum.inr C.tmS.k₁)) = ws.map C.outS.invFun) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ws.length + 1] (some (C.mkCfg (some (Sum.inl 9)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 3)) C.initVar S₁) ∧
      S₁ (Sum.inr (Sum.inr C.tmS.k₁)) = [] ∧
      S₁ (Sum.inl 2) = ws.reverse ++ S (Sum.inl 2) ∧
      ∀ k, k ≠ Sum.inr (Sum.inr C.tmS.k₁) → k ≠ Sum.inl 2 → S₁ k = S k := by
  induction ws generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inr (Sum.inr C.tmS.k₁)) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, zz01]
      change TM2.step C.fStmt ⟨some (Sum.inl 9), C.initVar, S⟩ =
        some ⟨some (Sum.inl 3), C.initVar, Function.update S (Sum.inr (Sum.inr C.tmS.k₁)) []⟩
      simp [FoldData.fStmt, hw]
    · intro k hks1 _; exact Function.update_of_ne hks1 _ _
  | cons b ws ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inr (Sum.inr C.tmS.k₁)) (ws.map C.outS.invFun))
      (Sum.inl 2) (b :: S (Sum.inl 2))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 9)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 9)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 9), C.initVar, S⟩ =
        some ⟨some (Sum.inl 9), C.initVar, S'⟩
      simp [FoldData.fStmt, hw, S']
    obtain ⟨S₁, heval, h1ks1, h12, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h1ks1, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep]; exact heval
    · rw [h12, show S' (Sum.inl 2) = b :: S (Sum.inl 2) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hks1 hk2
      rw [h1other k hks1 hk2]
      simp [S', Function.update_of_ne hk2, Function.update_of_ne hks1]

private lemma fold_p10 (C : FoldData) (ys : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h1 : S (Sum.inl 1) = ys) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[ys.length + 1] (some (C.mkCfg (some (Sum.inl 10)) C.initVar S)) =
        some (C.mkCfg (some (Sum.inl 11)) C.initVar S₁) ∧
      S₁ (Sum.inl 1) = [] ∧
      ∀ k, k ≠ Sum.inl 1 → S₁ k = S k := by
  induction ys generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 1) [], ?_, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, zz01]
      change TM2.step C.fStmt ⟨some (Sum.inl 10), C.initVar, S⟩ =
        some ⟨some (Sum.inl 11), C.initVar, Function.update S (Sum.inl 1) []⟩
      simp [FoldData.fStmt, h1]
    · intro k hk1; exact Function.update_of_ne hk1 _ _
  | cons b ys ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update S (Sum.inl 1) ys
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 10)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 10)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 10), C.initVar, S⟩ =
        some ⟨some (Sum.inl 10), C.initVar, S'⟩
      simp [FoldData.fStmt, h1, S']
    obtain ⟨S₁, heval, h11, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h11, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep]; exact heval
    · intro k hk1
      rw [h1other k hk1]
      exact Function.update_of_ne hk1 _ _

private lemma fold_p11 (C : FoldData) (zs : List Bool)
    (S : ∀ k : C.FK, List (C.fΓ k)) (h2 : S (Sum.inl 2) = zs) :
    ∃ S₁ : ∀ k : C.FK, List (C.fΓ k),
      (flip bind C.fTM.step)^[zs.length + 1] (some (C.mkCfg (some (Sum.inl 11)) C.initVar S)) =
        some (C.mkCfg none C.initVar S₁) ∧
      S₁ (Sum.inl 2) = [] ∧
      S₁ (Sum.inl 0) = zs.reverse ++ S (Sum.inl 0) ∧
      ∀ k, k ≠ Sum.inl 2 → k ≠ Sum.inl 0 → S₁ k = S k := by
  induction zs generalizing S with
  | nil =>
    refine ⟨Function.update S (Sum.inl 2) [], ?_, by simp, by simp, ?_⟩
    · rw [List.length_nil, zero_add, Function.iterate_one, zz01]
      change TM2.step C.fStmt ⟨some (Sum.inl 11), C.initVar, S⟩ =
        some ⟨none, C.initVar, Function.update S (Sum.inl 2) []⟩
      simp [FoldData.fStmt, h2]
    · intro k hk2 _; exact Function.update_of_ne hk2 _ _
  | cons b zs ih =>
    let S' : ∀ k : C.FK, List (C.fΓ k) := Function.update
      (Function.update S (Sum.inl 2) zs)
      (Sum.inl 0) (b :: S (Sum.inl 0))
    have hstep : C.fTM.step (C.mkCfg (some (Sum.inl 11)) C.initVar S) =
        some (C.mkCfg (some (Sum.inl 11)) C.initVar S') := by
      change TM2.step C.fStmt ⟨some (Sum.inl 11), C.initVar, S⟩ =
        some ⟨some (Sum.inl 11), C.initVar, S'⟩
      simp [FoldData.fStmt, h2, S']
    obtain ⟨S₁, heval, h12, h10, h1other⟩ := ih S' (by simp [S'])
    refine ⟨S₁, ?_, h12, ?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep]; exact heval
    · rw [h10, show S' (Sum.inl 0) = b :: S (Sum.inl 0) by simp [S'], List.reverse_cons,
        List.append_assoc, List.singleton_append]
    · intro k hk2 hk0
      rw [h1other k hk2 hk0]
      simp [S', Function.update_of_ne hk0, Function.update_of_ne hk2]

private lemma fold_one_iter (C : FoldData) (ps : Polynomial ℕ) (N M : ℕ)
    (A G rem B B' : List Bool)
    (hA : A.length ≤ N) (hG : G.length ≤ N) (hB : B.length ≤ M) (hB' : B'.length ≤ M)
    (hMs : TM2OutputsInTime C.tmS ((delimit (delimit A ++ B) ++ G).map C.inS.invFun)
      (some (B'.map C.outS.invFun)) (ps.eval (delimit (delimit A ++ B) ++ G).length)) :
    Nonempty (EvalsToInTime C.fTM.step
      (C.loopCfg A (delimit G ++ rem) B)
      (some (C.loopCfg A rem B'))
      (4 * N + 2 * M + 8 + ps.eval (5 * N + 2 * M + 3))) := by
  have hp3 : (flip bind C.fTM.step)^[1] (some (C.loopCfg A (delimit G ++ rem) B)) =
      some (C.mkCfg (some (Sum.inl 4)) C.initVar (C.loopStk A (delimit G ++ rem) B)) := by
    rw [Function.iterate_one, zz01]
    change TM2.step C.fStmt ⟨some (Sum.inl 3), C.initVar, _⟩ = _
    cases G <;> (simp [FoldData.fStmt, delimit, FoldData.loopStk]; rfl)
  obtain ⟨S₄, hp4, hS4_0, hS4_3, hS4_other⟩ :=
    fold_p4 C G rem (C.loopStk A (delimit G ++ rem) B) rfl
  simp only [FoldData.loopStk, List.append_nil] at hS4_3
  obtain ⟨S₅, hp5, hS5_3, hS5_ks0, hS5_other⟩ := fold_p5 C G.reverse S₄ hS4_3
  have hS4_ks0 : S₄ (Sum.inr (Sum.inr C.tmS.k₀)) = [] := by
    rw [hS4_other _ (by simp) (by simp)]; rfl
  rw [List.reverse_reverse, hS4_ks0, List.append_nil] at hS5_ks0
  have hS5_ks0' : S₅ (Sum.inr (Sum.inr C.tmS.k₀)) = (false :: G).map C.inS.invFun := by
    simpa only [List.map_cons] using hS5_ks0
  have hS5_2 : S₅ (Sum.inl 2) = B.reverse := by
    rw [hS5_other _ (by simp) (by simp), hS4_other _ (by simp) (by simp)]; rfl
  obtain ⟨S₆, hp6, hS6_2, hS6_ks0, hS6_other⟩ := fold_p6 C B.reverse (false :: G) S₅ hS5_2 hS5_ks0'
  rw [delimitRevAux_reverse] at hS6_ks0
  have hS6_1 : S₆ (Sum.inl 1) = A.reverse := by
    rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
      hS4_other _ (by simp) (by simp)]; rfl
  obtain ⟨S₇, hp7, hS7_1, hS7_4, hS7_ks0, hS7_other⟩ :=
    fold_p7 C A.reverse (true :: false :: (delimit B ++ G)) S₆ hS6_1 hS6_ks0
  rw [delimit2RevAux_reverse] at hS7_ks0
  have hS6_4 : S₆ (Sum.inl 4) = [] := by
    rw [hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
      hS4_other _ (by simp) (by simp)]; rfl
  rw [List.reverse_reverse, hS6_4, List.append_nil] at hS7_4
  obtain ⟨S₈, hp8, hS8_4, hS8_1, hS8_other⟩ := fold_p8 C A S₇ hS7_4
  rw [hS7_1, List.append_nil] at hS8_1
  let inpS := delimit (delimit A ++ B) ++ G
  have hcfg8 : C.mkCfg (some (Sum.inr (Sum.inr C.tmS.main))) C.initVar S₈ =
      C.embedS (Sum.inl 9) none C.tmI.initialState S₈ (initList C.tmS (inpS.map C.inS.invFun)) := by
    dsimp [FoldData.embedS, FoldData.mkCfg, FoldData.initVar, initList]
    congr 1; funext k; rcases k with (_ | _ | ks)
    · rfl
    · rfl
    · by_cases hks0 : ks = C.tmS.k₀
      · subst hks0
        dsimp [FoldData.mergeS]
        rw [hS8_other _ (by simp) (by simp), hS7_ks0]
        simp [inpS]
      · simp only [FoldData.mergeS, hks0, ↓reduceDIte]
        rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp [hks0]),
          hS6_other _ (by simp) (by simp [hks0]), hS5_other _ (by simp) (by simp [hks0]),
          hS4_other _ (by simp) (by simp)]
        rfl
  have hpS := fold_sim_tmS C none C.tmI.initialState S₈ hMs.steps _ _ hMs.evals_in_steps
  let c9 := C.embedS (Sum.inl 9) none C.tmI.initialState S₈ (haltList C.tmS (B'.map C.outS.invFun))
  have hc9_eq : c9 = C.mkCfg (some (Sum.inl 9)) C.initVar c9.stk := rfl
  have hc9_ks1 : c9.stk (Sum.inr (Sum.inr C.tmS.k₁)) = B'.map C.outS.invFun := by
    dsimp [c9, FoldData.embedS]; simp [haltList]
  obtain ⟨S₉, hp9, hS9_ks1, hS9_2, hS9_other⟩ := fold_p9 C B' c9.stk hc9_ks1
  have hc9_2 : c9.stk (Sum.inl 2) = [] := by
    dsimp [c9, FoldData.embedS]
    rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp)]
    exact hS6_2
  rw [hc9_2, List.append_nil] at hS9_2
  have hcfg9 : C.mkCfg (some (Sum.inl 3)) C.initVar S₉ = C.loopCfg A rem B' := by
    dsimp [FoldData.loopCfg, FoldData.mkCfg]
    congr 1; funext k; rcases k with (i | ki | ks)
    · fin_cases i
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp),
          hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp)]
        exact hS4_0
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        exact hS8_1
      · exact hS9_2
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp),
          hS6_other _ (by simp) (by simp)]
        exact hS5_3
      · simp only [FoldData.loopStk]
        rw [hS9_other _ (by simp) (by simp)]
        dsimp [c9, FoldData.embedS]
        exact hS8_4
    · simp only [FoldData.loopStk]
      rw [hS9_other _ (by simp) (by simp)]
      dsimp [c9, FoldData.embedS]
      rw [hS8_other _ (by simp) (by simp), hS7_other _ (by simp) (by simp) (by simp),
        hS6_other _ (by simp) (by simp), hS5_other _ (by simp) (by simp),
        hS4_other _ (by simp) (by simp)]
      rfl
    · simp only [FoldData.loopStk]
      by_cases hks1 : ks = C.tmS.k₁
      · subst hks1; exact hS9_ks1
      · rw [hS9_other _ (by simp [hks1]) (by simp)]
        dsimp [c9, FoldData.embedS, haltList]
        simp [hks1]
  have hinpS_len : inpS.length ≤ 5 * N + 2 * M + 3 := by
    simp only [inpS, List.length_append, length_delimit]
    omega
  have hMs_le : hMs.steps ≤ ps.eval (5 * N + 2 * M + 3) :=
    le_trans hMs.steps_le_m (poly_eval_mono ps hinpS_len)
  let e34 := EvalsTo.trans C.fTM.step _ _ _ ⟨1, hp3⟩ ⟨G.length + 1, hp4⟩
  let e56 := EvalsTo.trans C.fTM.step _ _ _ ⟨G.reverse.length + 1, hp5⟩ ⟨B.reverse.length + 1, hp6⟩
  let e78 := EvalsTo.trans C.fTM.step _ _ _ ⟨A.reverse.length + 1, hp7⟩ ⟨A.length + 1, hp8⟩
  rw [← hcfg8] at hpS
  rw [← hc9_eq, hcfg9] at hp9
  let eS9 := EvalsTo.trans C.fTM.step _ _ _ ⟨hMs.steps, hpS⟩ ⟨B'.length + 1, hp9⟩
  let eAll := EvalsTo.trans C.fTM.step _ _ _
    (EvalsTo.trans C.fTM.step _ _ _ e34 e56)
    (EvalsTo.trans C.fTM.step _ _ _ e78 eS9)
  refine ⟨⟨eAll, ?_⟩⟩
  dsimp only [eAll, e34, e56, e78, eS9, EvalsTo.trans]
  simp only [List.length_reverse]
  omega

theorem isPolyTime_foldlCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {init : α → β} {step : (α × β) × γ → β}
    (hinit : IsPolyTime init) (hstep : IsPolyTime step)
    (B : Polynomial ℕ)
    (hB : ∀ (a : α) (done rem : List γ),
      (bitEncode (done.foldl (fun b g => step ((a, b), g)) (init a))).length ≤
        B.eval (bitEncode (a, done ++ rem)).length) :
    IsPolyTime (fun p : α × List γ => p.2.foldl (fun b g => step ((p.1, b), g)) (init p.1)) := by
  rcases hinit with ⟨Mi⟩
  rcases hstep with ⟨Ms⟩
  let C : FoldData := {
    tmI := Mi.tm
    tmS := Ms.tm
    inI := Mi.inputAlphabet
    outI := Mi.outputAlphabet
    inS := Ms.inputAlphabet
    outS := Ms.outputAlphabet
  }
  let polySIn : Polynomial ℕ := Polynomial.C 5 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 3
  let polyIter : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 8 + Ms.time.comp polySIn
  let totalTime : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 2 * B + Polynomial.C 6 +
      Mi.time + Polynomial.X * polyIter
  have hout : ∀ p : α × List γ, Nonempty (TM2OutputsInTime C.fTM
      (List.map (Equiv.refl Bool).invFun ((BitstringEncoding.toEncoding (α := α × List γ)).encode p))
      (some (List.map (Equiv.refl Bool).invFun
        ((BitstringEncoding.toEncoding (α := β)).encode
          (p.2.foldl (fun b g => step ((p.1, b), g)) (init p.1)))))
      (totalTime.eval ((BitstringEncoding.toEncoding (α := α × List γ)).encode p).length)) :=
    fun ⟨a, gs⟩ => by
      let A : List Bool := bitEncode a
      let GS : List Bool := bitEncode gs
      let N : ℕ := (delimit A ++ GS).length
      let M : ℕ := B.eval N
      let fStep := fun (b : β) (g : γ) => step ((a, b), g)
      let res : β := gs.foldl fStep (init a)
      change Nonempty (TM2OutputsInTime C.fTM (List.map (Equiv.refl Bool).invFun (delimit A ++ GS))
        (some (List.map (Equiv.refl Bool).invFun (bitEncode res))) (totalTime.eval N))
      simp only [Equiv.refl, List.map_id]
      have hA_le : A.length ≤ N := by simp only [N, List.length_append, length_delimit]; omega
      have hGS_le : GS.length ≤ N := by simp only [N, List.length_append]; omega
      have hgs_len : gs.length ≤ N := le_trans (list_length_le_bitEncode_length gs) hGS_le
      let c0 := initList C.fTM (delimit A ++ GS)
      have hc0_eq : c0 = C.mkCfg (some (Sum.inl 0)) C.initVar c0.stk := rfl
      have hc0_in : c0.stk (Sum.inl 0) = delimit A ++ GS := by simp [c0, FoldData.fTM, initList]
      have hc0_other : ∀ k : C.FK, k ≠ Sum.inl 0 → c0.stk k = [] := by
        intro k hk; simp [c0, FoldData.fTM, initList, hk]
      obtain ⟨S₁, hp0, hS1_0, hS1_1, hS1_4, hS1_other⟩ := fold_p0 C A GS c0.stk hc0_in
      rw [hc0_other (Sum.inl 1) (by simp), List.append_nil] at hS1_1
      rw [hc0_other (Sum.inl 4) (by simp), List.append_nil] at hS1_4
      obtain ⟨S₂, hp1, hS2_4, hS2_ki0, hS2_other⟩ := fold_p1 C A.reverse S₁ hS1_4
      have hS1_ki0 : S₁ (Sum.inr (Sum.inl C.tmI.k₀)) = [] := by
        rw [hS1_other _ (by simp) (by simp) (by simp)]; exact hc0_other _ (by simp)
      rw [List.reverse_reverse, hS1_ki0, List.append_nil] at hS2_ki0
      have hMi_out : TM2OutputsInTime C.tmI (A.map C.inI.invFun)
          (some ((bitEncode (init a)).map C.outI.invFun)) (Mi.time.eval A.length) :=
        Mi.outputsFun a
      have hMi_le : hMi_out.steps ≤ Mi.time.eval N :=
        le_trans hMi_out.steps_le_m (poly_eval_mono Mi.time hA_le)
      have hcfg2 : C.mkCfg (some (Sum.inr (Sum.inl C.tmI.main))) C.initVar S₂ =
          C.embedI (Sum.inl 2) none C.tmS.initialState S₂ (initList C.tmI (A.map C.inI.invFun)) := by
        dsimp [FoldData.embedI, FoldData.mkCfg, FoldData.initVar, initList]
        congr 1; funext k; rcases k with (_ | ki | _)
        · rfl
        · by_cases hki0 : ki = C.tmI.k₀
          · subst hki0; simp [hS2_ki0]
          · simp only [FoldData.mergeI, hki0, ↓reduceDIte]
            rw [hS2_other _ (by simp) (by simp [hki0]),
              hS1_other _ (by simp) (by simp) (by simp), hc0_other _ (by simp)]
        · rfl
      have hpI := fold_sim_tmI C none C.tmS.initialState S₂ hMi_out.steps _ _ hMi_out.evals_in_steps
      let B₀ := bitEncode (init a)
      let c2 := C.embedI (Sum.inl 2) none C.tmS.initialState S₂
        (haltList C.tmI (B₀.map C.outI.invFun))
      have hc2_eq : c2 = C.mkCfg (some (Sum.inl 2)) C.initVar c2.stk := rfl
      have hc2_ki1 : c2.stk (Sum.inr (Sum.inl C.tmI.k₁)) = B₀.map C.outI.invFun := by
        dsimp [c2, FoldData.embedI]; simp [haltList]
      obtain ⟨S₃, hp2, hS3_ki1, hS3_2, hS3_other⟩ := fold_p2 C B₀ c2.stk hc2_ki1
      have hc2_2 : c2.stk (Sum.inl 2) = [] := by
        dsimp [c2, FoldData.embedI]
        rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
          hc0_other _ (by simp)]
      rw [hc2_2, List.append_nil] at hS3_2
      have hcfg3 : C.mkCfg (some (Sum.inl 3)) C.initVar S₃ = C.loopCfg A GS B₀ := by
        dsimp [FoldData.loopCfg, FoldData.mkCfg]
        congr 1; funext k; rcases k with (i | ki | ks)
        · fin_cases i
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]
            rw [hS2_other _ (by simp) (by simp)]; exact hS1_0
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]
            rw [hS2_other _ (by simp) (by simp)]; exact hS1_1
          · exact hS3_2
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]
            rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
              hc0_other _ (by simp)]
          · simp only [FoldData.loopStk]
            rw [hS3_other _ (by simp) (by simp)]
            dsimp [c2, FoldData.embedI]; exact hS2_4
        · simp only [FoldData.loopStk]
          by_cases hki1 : ki = C.tmI.k₁
          · subst hki1; exact hS3_ki1
          · rw [hS3_other _ (by simp [hki1]) (by simp)]
            dsimp [c2, FoldData.embedI, haltList]; simp [hki1]
        · simp only [FoldData.loopStk]
          rw [hS3_other _ (by simp) (by simp)]
          dsimp [c2, FoldData.embedI]
          rw [hS2_other _ (by simp) (by simp), hS1_other _ (by simp) (by simp) (by simp),
            hc0_other _ (by simp)]
      have hB0_le : B₀.length ≤ M := by
        have h1 := hB a [] gs
        rw [List.nil_append, List.foldl_nil] at h1
        exact h1
      let stepBound := 4 * N + 2 * M + 8 + Ms.time.eval (5 * N + 2 * M + 3)
      have hLoop : ∀ (rem done : List γ), done ++ rem = gs →
          Nonempty (EvalsToInTime C.fTM.step
            (C.loopCfg A (bitEncode rem) (bitEncode (done.foldl fStep (init a))))
            (some (C.loopCfg A [] (bitEncode res)))
            (rem.length * stepBound)) := by
        intro rem
        induction rem with
        | nil =>
          intro done hdone
          rw [List.append_nil] at hdone
          subst hdone
          simp only [bitEncode_nil, List.length_nil, zero_mul]
          exact ⟨EvalsToInTime.refl _ _⟩
        | cons g rem' ih =>
          intro done hdone
          let acc := done.foldl fStep (init a)
          let acc' := (done ++ [g]).foldl fStep (init a)
          have hacc' : acc' = step ((a, acc), g) := by
            simp [acc', acc, fStep]
          have hG_mem : g ∈ gs := by
            rw [← hdone]; exact List.mem_append_right _ List.mem_cons_self
          have hG_le : (bitEncode g).length ≤ N :=
            le_trans (elem_bitEncode_le_list_bitEncode hG_mem) hGS_le
          have hB_cur : (bitEncode acc).length ≤ M := by
            have h1 := hB a done (g :: rem')
            rw [hdone] at h1; exact h1
          have hdone' : (done ++ [g]) ++ rem' = gs := by
            rw [List.append_assoc, List.singleton_append]; exact hdone
          have hB_nxt : (bitEncode acc').length ≤ M := by
            have h1 := hB a (done ++ [g]) rem'
            rw [hdone'] at h1; exact h1
          have hMs_g : TM2OutputsInTime C.tmS
              ((delimit (delimit A ++ bitEncode acc) ++ bitEncode g).map C.inS.invFun)
              (some ((bitEncode acc').map C.outS.invFun))
              (Ms.time.eval (delimit (delimit A ++ bitEncode acc) ++ bitEncode g).length) := by
            rw [hacc']
            exact Ms.outputsFun ((a, acc), g)
          obtain ⟨hone⟩ := fold_one_iter C Ms.time N M A (bitEncode g) (bitEncode rem')
            (bitEncode acc) (bitEncode acc') hA_le hG_le hB_cur hB_nxt hMs_g
          rw [bitEncode_cons]
          obtain ⟨hrest⟩ := ih (done ++ [g]) hdone'
          have hcomb := EvalsToInTime.trans C.fTM.step _ _ _ _ _ hone hrest
          refine ⟨evalsInTime_mono hcomb ?_⟩
          have hmul : (g :: rem').length * stepBound = rem'.length * stepBound + stepBound := by
            rw [List.length_cons]; ring
          rw [hmul]
      obtain ⟨hLoop0⟩ := hLoop gs [] (List.nil_append gs)
      let B_fin := bitEncode res
      have hBfin_le : B_fin.length ≤ M := by
        have h1 := hB a gs []
        rw [List.append_nil] at h1; exact h1
      have hpEnd0 : (flip bind C.fTM.step)^[1] (some (C.loopCfg A [] B_fin)) =
          some (C.mkCfg (some (Sum.inl 10)) C.initVar (C.loopStk A [] B_fin)) := by
        rw [Function.iterate_one, zz01]
        change TM2.step C.fStmt ⟨some (Sum.inl 3), C.initVar, _⟩ = _
        simp [FoldData.fStmt, FoldData.loopStk]; rfl
      obtain ⟨S₁₀, hp10, hS10_1, hS10_other⟩ := fold_p10 C A.reverse (C.loopStk A [] B_fin) rfl
      have hS10_2 : S₁₀ (Sum.inl 2) = B_fin.reverse := by
        rw [hS10_other _ (by simp)]; rfl
      obtain ⟨S₁₁, hp11, hS11_2, hS11_0, hS11_other⟩ := fold_p11 C B_fin.reverse S₁₀ hS10_2
      have hS10_0 : S₁₀ (Sum.inl 0) = [] := by
        rw [hS10_other _ (by simp)]; rfl
      rw [List.reverse_reverse, hS10_0, List.append_nil] at hS11_0
      have hhalt : C.mkCfg none C.initVar S₁₁ = haltList C.fTM B_fin := by
        dsimp [FoldData.mkCfg, FoldData.initVar, haltList, FoldData.fTM]
        congr 1; funext k; rcases k with (i | ki | ks)
        · fin_cases i <;> dsimp only
          · simp [hS11_0]
          · rw [hS11_other _ (by simp) (by simp)]; exact hS10_1
          · exact hS11_2
          · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
          · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
        · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
        · rw [hS11_other _ (by simp) (by simp), hS10_other _ (by simp)]; rfl
      rw [← hc0_eq] at hp0
      rw [← hcfg2] at hpI
      rw [← hc2_eq, hcfg3] at hp2
      rw [hhalt] at hp11
      let eInit0 := EvalsTo.trans C.fTM.step _ _ _ ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
      let eInit1 := EvalsTo.trans C.fTM.step _ _ _ ⟨hMi_out.steps, hpI⟩ ⟨B₀.length + 1, hp2⟩
      let eInit : EvalsToInTime C.fTM.step c0 (some (C.loopCfg A GS B₀))
          (2 * N + M + 3 + Mi.time.eval N) :=
        ⟨EvalsTo.trans C.fTM.step _ _ _ eInit0 eInit1, by
          dsimp only [eInit0, eInit1, EvalsTo.trans]
          simp only [List.length_reverse]; omega⟩
      let eEnd0 := EvalsTo.trans C.fTM.step _ _ _ ⟨1, hpEnd0⟩ ⟨A.reverse.length + 1, hp10⟩
      let eEnd : EvalsToInTime C.fTM.step (C.loopCfg A [] B_fin) (some (haltList C.fTM B_fin))
          (N + M + 3) :=
        ⟨EvalsTo.trans C.fTM.step _ _ _ eEnd0 ⟨B_fin.reverse.length + 1, hp11⟩,
          by dsimp only [eEnd0, EvalsTo.trans]; simp only [List.length_reverse]; omega⟩
      let eAll := EvalsToInTime.trans C.fTM.step _ _ _ _ _
        (EvalsToInTime.trans C.fTM.step _ _ _ _ _ eInit hLoop0) eEnd
      refine ⟨evalsInTime_mono eAll ?_⟩
      have hLoopBound : gs.length * stepBound ≤ N * polyIter.eval N := by
        refine Nat.mul_le_mul hgs_len ?_
        simp only [stepBound, polyIter, polySIn, M, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp]
        omega
      simp only [totalTime, M, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      omega
  exact ⟨{
    tm := C.fTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := totalTime
    outputsFun := fun p => Classical.choice (hout p)
  }⟩

private lemma foldl_append_flatMap {γ δ : Type} (h : γ → List δ) (xs : List γ) (acc : List δ) :
    xs.foldl (fun b g => b ++ h g) acc = acc ++ xs.flatMap h := by
  induction xs generalizing acc with
  | nil => simp
  | cons g xs ih =>
    simp only [List.foldl_cons, List.flatMap_cons, ih, List.append_assoc]

theorem isPolyTime_flatMap {γ δ : Type} [BitstringEncoding γ] [BitstringEncoding δ]
    {h : γ → List δ} (hh : IsPolyTime h) :
    IsPolyTime (fun xs : List γ => xs.flatMap h) := by
  rcases hh with ⟨Mh⟩
  have hh' : IsPolyTime h := ⟨Mh⟩
  let Bh : ℕ := maxPushes Mh.tm
  let polyH : Polynomial ℕ := Polynomial.X + Mh.time * Polynomial.C Bh
  let B : Polynomial ℕ := Polynomial.X * polyH
  have hStep : IsPolyTime (fun p : (Bool × List δ) × γ => p.1.2 ++ h p.2) :=
    zz00
      (zz02
        (zz00 isPolyTime_fst isPolyTime_snd)
        (zz00 isPolyTime_snd hh'))
      isPolyTime_append
  have hFold : IsPolyTime
      (fun p : Bool × List γ => p.2.foldl (fun b g => b ++ h g) ([] : List δ)) := by
    refine isPolyTime_foldlCtx (isPolyTime_const []) hStep B ?_
    intro a done rem
    rw [foldl_append_flatMap, List.nil_append]
    let N := (bitEncode (a, done ++ rem)).length
    have hrem_le : (bitEncode (done ++ rem)).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append]; omega
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1; omega
    have helem : ∀ g ∈ done, (bitEncode (h g)).length ≤ polyH.eval N := by
      intro g hg
      have hg_mem : g ∈ done ++ rem := List.mem_append_left _ hg
      have hg_len : (bitEncode g).length ≤ N :=
        le_trans (elem_bitEncode_le_list_bitEncode hg_mem) hrem_le
      have hout := Mh.outputsFun g
      have h1 := evals_stk_length_le Mh.tm hout.steps _ _ hout.evals_in_steps Mh.tm.k₁
      rw [haltList_stk_k1, List.length_map] at h1
      have h0 := initList_stk_length_le Mh.tm
        ((bitEncode g).map Mh.inputAlphabet.invFun) Mh.tm.k₁
      rw [List.length_map] at h0
      have h2 : (bitEncode (h g)).length ≤ (bitEncode g).length + hout.steps * Bh :=
        le_trans h1 (Nat.add_le_add_right h0 _)
      have h3 : hout.steps ≤ Mh.time.eval N :=
        le_trans hout.steps_le_m (poly_eval_mono Mh.time hg_len)
      have h4 : hout.steps * Bh ≤ Mh.time.eval N * Bh := Nat.mul_le_mul_right Bh h3
      simp only [polyH, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    have hsum : ∀ sub : List γ, (∀ g ∈ sub, (bitEncode (h g)).length ≤ polyH.eval N) →
        (bitEncode (sub.flatMap h)).length ≤ sub.length * polyH.eval N := by
      intro sub hsub
      induction sub with
      | nil => simp [bitEncode_nil]
      | cons g sub ih =>
        rw [List.flatMap_cons, bitEncode_append, List.length_append, List.length_cons,
          Nat.succ_mul]
        have hg1 := hsub g List.mem_cons_self
        have hg2 := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        omega
    have hbound := hsum done helem
    have hmul : done.length * polyH.eval N ≤ N * polyH.eval N :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_mul, Polynomial.eval_X]
    exact le_trans hbound hmul
  have hPair : IsPolyTime (fun xs : List γ => (false, xs)) :=
    zz02 (isPolyTime_const false) isPolyTime_id
  have hComp := zz00 hPair hFold
  have heq : (fun xs : List γ => xs.foldl (fun b g => b ++ h g) []) = (fun xs => xs.flatMap h) := by
    funext xs; rw [foldl_append_flatMap, List.nil_append]
  exact heq ▸ hComp

theorem isPolyTime_map {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {g : α → β} (hg : IsPolyTime g) :
    IsPolyTime (fun xs : List α => xs.map g) := by
  have h1 : IsPolyTime (fun xs : List α => xs.flatMap (fun a => [g a])) :=
    isPolyTime_flatMap (zz00 hg isPolyTime_singleton)
  have heq : (fun xs : List α => xs.flatMap (fun a => [g a])) = List.map g := by
    funext xs; induction xs with
    | nil => rfl
    | cons a xs ih => simp [ih]
  exact heq ▸ h1

private lemma foldl_append_mapPair {α β : Type} (a : α) (xs : List β) (acc : List (α × β)) :
    xs.foldl (fun b g => b ++ [(a, g)]) acc = acc ++ xs.map (fun g => (a, g)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons g xs ih => simp only [List.foldl_cons, List.map_cons, ih, List.append_assoc,
      List.singleton_append]

theorem isPolyTime_distribRight {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (fun p : α × List β => p.2.map (fun b => (p.1, b))) := by
  let B : Polynomial ℕ :=
    Polynomial.X * (Polynomial.C 6 * Polynomial.X + Polynomial.C 3)
  have hStep : IsPolyTime (fun q : (α × List (α × β)) × β => q.1.2 ++ [(q.1.1, q.2)]) :=
    zz00
      (zz02
        (zz00 isPolyTime_fst isPolyTime_snd)
        (zz00
          (zz02 (zz00 isPolyTime_fst isPolyTime_fst) isPolyTime_snd)
          isPolyTime_singleton))
      isPolyTime_append
  have hFold := isPolyTime_foldlCtx (isPolyTime_const ([] : List (α × β))) hStep B ?_
  · have heq : (fun p : α × List β => p.2.foldl (fun b g => b ++ [(p.1, g)]) []) =
        (fun p : α × List β => p.2.map (fun b => (p.1, b))) := by
      funext ⟨a, xs⟩; rw [foldl_append_mapPair, List.nil_append]
    exact heq ▸ hFold
  · intro a done rem
    rw [foldl_append_mapPair, List.nil_append]
    let N := (bitEncode (a, done ++ rem)).length
    have hA_le : (bitEncode a).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
    have hrem_le : (bitEncode (done ++ rem)).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append]; omega
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1; omega
    have hsum : ∀ sub : List β, (∀ g ∈ sub, (bitEncode g).length ≤ N) →
        (bitEncode (sub.map (fun g => (a, g)))).length ≤ sub.length * (6 * N + 3) := by
      intro sub hsub
      induction sub with
      | nil => simp [bitEncode_nil]
      | cons g sub ih =>
        rw [List.map_cons, bitEncode_cons, List.length_append, length_delimit, bitEncode_pair,
          List.length_append, length_delimit]
        have hmul : (g :: sub).length * (6 * N + 3) = sub.length * (6 * N + 3) + (6 * N + 3) := by
          rw [List.length_cons]; ring
        rw [hmul]
        have hg1 := hsub g List.mem_cons_self
        have hg2 := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        omega
    have hbound := hsum done (fun g hg =>
      le_trans (elem_bitEncode_le_list_bitEncode (List.mem_append_left _ hg)) hrem_le)
    have hmul : done.length * (6 * N + 3) ≤ N * (6 * N + 3) :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    exact le_trans hbound hmul

def ofBitsLE : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * ofBitsLE bs

private lemma getLast?_cons_nonempty {α : Type*} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => contradiction
  | cons _ _ => rfl

lemma getLast?_ne_nil {α : Type*} {l : List α} {x : α} (h : l.getLast? = some x) :
    l ≠ [] := by
  intro h0; subst h0; cases h

lemma bitEncode_nat_eq (n : ℕ) : bitEncode n = encodeNat n := rfl

private lemma ofBitsLE_encodePosNum (p : PosNum) : ofBitsLE (encodePosNum p) = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    change 0 + 2 * ofBitsLE (encodePosNum q) = (q : ℕ) + (q : ℕ)
    omega
  | bit1 q ih =>
    change 1 + 2 * ofBitsLE (encodePosNum q) = (q : ℕ) + (q : ℕ) + 1
    omega

lemma ofBitsLE_encodeNat (n : ℕ) : ofBitsLE (encodeNat n) = n := by
  unfold encodeNat
  have hm : ((n : Num) : ℕ) = n := Num.to_of_nat n
  cases h : (n : Num) with
  | zero =>
    rw [h] at hm
    simpa [encodeNum, ofBitsLE] using hm
  | pos p =>
    rw [h] at hm
    simpa [encodeNum, ofBitsLE_encodePosNum] using hm

private lemma encodePosNum_getLast (p : PosNum) : (encodePosNum p).getLast? = some true := by
  induction p with
  | one => rfl
  | bit0 q ih =>
    rw [encodePosNum, getLast?_cons_nonempty _ (encodePosNum_nonempty q)]
    exact ih
  | bit1 q ih =>
    rw [encodePosNum, getLast?_cons_nonempty _ (encodePosNum_nonempty q)]
    exact ih

lemma encodeNat_canonical (n : ℕ) :
    encodeNat n = [] ∨ (encodeNat n).getLast? = some true := by
  unfold encodeNat
  cases (n : Num) with
  | zero => exact Or.inl rfl
  | pos p => exact Or.inr (encodePosNum_getLast p)

private lemma ofBitsLE_pos_of_getLast_true {bs : List Bool} (h : bs.getLast? = some true) :
    0 < ofBitsLE bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases b
      · cases h
      · simp [ofBitsLE]
    | cons c cs =>
      have h1 := ih h
      rw [ofBitsLE]
      omega

private lemma tail_canonical {b : Bool} {bs : List Bool}
    (h : (b :: bs).getLast? = some true) : bs = [] ∨ bs.getLast? = some true := by
  cases bs with
  | nil => exact Or.inl rfl
  | cons c cs => exact Or.inr h

private lemma ofBitsLE_inj_canonical {xs ys : List Bool}
    (hx : xs = [] ∨ xs.getLast? = some true)
    (hy : ys = [] ∨ ys.getLast? = some true)
    (heq : ofBitsLE xs = ofBitsLE ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    rcases hy with rfl | hyl
    · rfl
    · exfalso
      have hpos := ofBitsLE_pos_of_getLast_true hyl
      change 0 = ofBitsLE ys at heq
      omega
  | cons a xs ih =>
    have hxl : (a :: xs).getLast? = some true := hx.resolve_left (List.cons_ne_nil _ _)
    rcases hy with rfl | hyl
    · exfalso
      have hpos := ofBitsLE_pos_of_getLast_true hxl
      change ofBitsLE (a :: xs) = 0 at heq
      omega
    · cases ys with
      | nil => cases hyl
      | cons b ys =>
        rw [ofBitsLE, ofBitsLE] at heq
        have hab : a = b := by cases a <;> cases b <;> simp at heq ⊢ <;> omega
        have hrest : ofBitsLE xs = ofBitsLE ys := by cases a <;> cases b <;> simp at heq <;> omega
        rw [hab, ih (tail_canonical hxl) (tail_canonical hyl) hrest]

private lemma encodeNat_eq_of_ofBitsLE {n : ℕ} {bs : List Bool}
    (hbs : bs = [] ∨ bs.getLast? = some true) (hval : ofBitsLE bs = n) :
    encodeNat n = bs :=
  ofBitsLE_inj_canonical (encodeNat_canonical n) hbs (by rw [ofBitsLE_encodeNat, hval])

lemma encodeNat_zero : encodeNat 0 = [] := rfl

private lemma encodeNat_ne_nil_of_pos {n : ℕ} (hn : n ≠ 0) : encodeNat n ≠ [] := by
  intro h
  have h0 := ofBitsLE_encodeNat n
  rw [h, ofBitsLE] at h0
  exact hn h0.symm

lemma ofBitsLE_lt_two_pow (bs : List Bool) : ofBitsLE bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [ofBitsLE]
  | cons b bs ih =>
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    simp only [ofBitsLE, List.length_cons, Nat.pow_succ]
    omega

lemma two_pow_pred_le_of_getLast_true {bs : List Bool} (h : bs.getLast? = some true) :
    2 ^ (bs.length - 1) ≤ ofBitsLE bs := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases b
      · cases h
      · simp [ofBitsLE]
    | cons c cs =>
      have h1 := ih h
      simp only [List.length_cons, Nat.add_sub_cancel, ofBitsLE] at h1 ⊢
      rw [Nat.pow_succ]
      omega

lemma encodeNat_length_le_of_lt_two_pow (n m : ℕ) (h : n < 2 ^ m) :
    (encodeNat n).length ≤ m := by
  rcases encodeNat_canonical n with h0 | hlast
  · rw [h0]; simp
  · have h1 := two_pow_pred_le_of_getLast_true hlast
    rw [ofBitsLE_encodeNat] at h1
    have hne : (encodeNat n).length ≠ 0 :=
      List.length_pos_iff.mpr (getLast?_ne_nil hlast) |> Nat.ne_of_gt
    have hlt : (encodeNat n).length - 1 < m :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 h)
    omega

private lemma ofBitsLE_replicate_false_append (k : ℕ) (bs : List Bool) :
    ofBitsLE (List.replicate k false ++ bs) = 2 ^ k * ofBitsLE bs := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, ofBitsLE, Bool.toNat_false, zero_add, ih,
      Nat.pow_succ]
    ring

private lemma getLast?_append_of_ne_nil {α : Type*} (xs : List α) {ys : List α} (hys : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append, getLast?_cons_nonempty _ (List.append_ne_nil_of_right_ne_nil xs hys), ih]

private def addBits : Bool → List Bool → List Bool → List Bool
  | false, [], [] => []
  | true, [], [] => [true]
  | c, x :: xs, [] => xor x c :: addBits (x && c) xs []
  | c, [], y :: ys => xor y c :: addBits (y && c) [] ys
  | c, x :: xs, y :: ys =>
    xor (xor x y) c :: addBits ((x && y) || (x && c) || (y && c)) xs ys

private lemma ofBitsLE_addBits (c : Bool) (xs ys : List Bool) :
    ofBitsLE (addBits c xs ys) = c.toNat + ofBitsLE xs + ofBitsLE ys := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addBits, ofBitsLE]
    | cons y ys ihy =>
      simp only [addBits, ofBitsLE, ihy]
      cases c <;> cases y <;> (simp; try omega)
  | cons x xs ihx =>
    cases ys with
    | nil =>
      simp only [addBits, ofBitsLE, ihx]
      cases c <;> cases x <;> (simp; try omega)
    | cons y ys =>
      simp only [addBits, ofBitsLE, ihx]
      cases c <;> cases x <;> cases y <;> (simp; try omega)

private lemma addBits_getLast_true (c : Bool) (xs ys : List Bool)
    (hne : c = true ∨ xs ≠ [] ∨ ys ≠ [])
    (hx : xs = [] ∨ xs.getLast? = some true)
    (hy : ys = [] ∨ ys.getLast? = some true) :
    (addBits c xs ys).getLast? = some true := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil =>
      rcases hne with rfl | h | h
      · simp [addBits]
      · contradiction
      · contradiction
    | cons y ys ihy =>
      have hyl : (y :: ys).getLast? = some true := hy.resolve_left (List.cons_ne_nil _ _)
      cases ys with
      | nil =>
        have hy_true : y = true := by cases y; cases hyl; rfl
        subst hy_true
        cases c <;> simp [addBits]
      | cons y2 ys2 =>
        have hrec := ihy (y && c) (Or.inr (Or.inr (List.cons_ne_nil _ _))) (Or.inr hyl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
  | cons x xs ihx =>
    have hxl : (x :: xs).getLast? = some true := hx.resolve_left (List.cons_ne_nil _ _)
    cases ys with
    | nil =>
      cases xs with
      | nil =>
        have hx_true : x = true := by cases x; cases hxl; rfl
        subst hx_true
        cases c <;> simp [addBits]
      | cons x2 xs2 =>
        have hrec := ihx (x && c) [] (Or.inr (Or.inl (List.cons_ne_nil _ _)))
          (Or.inr hxl) (Or.inl rfl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec
    | cons y ys =>
      have hyl : (y :: ys).getLast? = some true := hy.resolve_left (List.cons_ne_nil _ _)
      cases xs with
      | nil =>
        cases ys with
        | nil =>
          have hx_true : x = true := by cases x; cases hxl; rfl
          have hy_true : y = true := by cases y; cases hyl; rfl
          subst hx_true; subst hy_true
          cases c <;> simp [addBits]
        | cons y2 ys2 =>
          have hrec := ihx ((x && y) || (x && c) || (y && c)) (y2 :: ys2)
            (Or.inr (Or.inr (List.cons_ne_nil _ _))) (Or.inl rfl) (Or.inr hyl)
          rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
          exact hrec
      | cons x2 xs2 =>
        have hrec := ihx ((x && y) || (x && c) || (y && c)) ys
          (Or.inr (Or.inl (List.cons_ne_nil _ _))) (Or.inr hxl) (tail_canonical hyl)
        rw [addBits, getLast?_cons_nonempty _ (getLast?_ne_nil hrec)]
        exact hrec

private lemma encodeNat_add (a b : ℕ) :
    encodeNat (a + b) = addBits false (encodeNat a) (encodeNat b) := by
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩; simp [encodeNat_zero, addBits]
  · have hne : false = true ∨ encodeNat a ≠ [] ∨ encodeNat b ≠ [] := by
      rcases eq_or_ne a 0 with rfl | ha
      · have hb : b ≠ 0 := fun hb => hab ⟨rfl, hb⟩
        exact Or.inr (Or.inr (encodeNat_ne_nil_of_pos hb))
      · exact Or.inr (Or.inl (encodeNat_ne_nil_of_pos ha))
    apply encodeNat_eq_of_ofBitsLE
    · exact Or.inr (addBits_getLast_true false _ _ hne
        (encodeNat_canonical a) (encodeNat_canonical b))
    · rw [ofBitsLE_addBits, Bool.toNat_false, zero_add, ofBitsLE_encodeNat, ofBitsLE_encodeNat]

private abbrev addNatTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 4
  main := 0
  σ := Option Bool × Option Bool × Bool
  initialState := (none, none, false)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.getD false)
          (.pop 0 (fun v o => (o, v.2.1, v.2.2))
            (.push 1 (fun v => v.1.getD false)
              (.load (fun _ => (none, none, false)) (.goto (fun _ => 0)))))
          (.load (fun _ => (none, none, false)) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => 1))))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 2 (fun v ox => (ox, v.2.1, v.2.2))
        (.pop 0 (fun v oy => (v.1, oy, v.2.2))
          (.branch (fun v => v.1.isSome || v.2.1.isSome)
            (.push 1 (fun v => xor (xor (v.1.getD false) (v.2.1.getD false)) v.2.2)
              (.load (fun v =>
                let x := v.1.getD false
                let y := v.2.1.getD false
                let c := v.2.2
                (none, none, (x && y) || (x && c) || (y && c)))
                (.goto (fun _ => 2))))
            (.branch (fun v => v.2.2)
              (.push 1 (fun _ => true)
                (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))
              (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))))
    | 3 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 0 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, false)) (.goto (fun _ => 3))))
          .halt)

private abbrev mkAddCfg (l : Option (Fin 4)) (c : Bool) (s0 s1 s2 : List Bool) : addNatTM.Cfg :=
  ⟨l, (none, none, c), fun i => if i = 0 then s0 else if i = 1 then s1 else s2⟩

private lemma add_p0 (xs rest acc : List Bool) :
    (flip bind addNatTM.step)^[xs.length + 1]
      (some (mkAddCfg (some 0) false (delimit xs ++ rest) acc [])) =
      some (mkAddCfg (some 1) false rest (xs.reverse ++ acc) []) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, zz01]
    change TM2.step addNatTM.m ⟨some 0, _, _⟩ = some ⟨some 1, _, _⟩
    simp only [addNatTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : addNatTM.step (mkAddCfg (some 0) false (delimit (b :: xs) ++ rest) acc []) =
        some (mkAddCfg (some 0) false (delimit xs ++ rest) (b :: acc) []) := by
      change TM2.step addNatTM.m ⟨some 0, _, _⟩ = some ⟨some 0, _, _⟩
      simp only [addNatTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        ↓reduceIte, List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma add_p1 (zs s0 acc : List Bool) :
    (flip bind addNatTM.step)^[zs.length + 1] (some (mkAddCfg (some 1) false s0 zs acc)) =
      some (mkAddCfg (some 2) false s0 [] (zs.reverse ++ acc)) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, zz01]
    change TM2.step addNatTM.m ⟨some 1, _, _⟩ = some ⟨some 2, _, _⟩
    simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : addNatTM.step (mkAddCfg (some 1) false s0 (b :: zs) acc) =
        some (mkAddCfg (some 1) false s0 zs (b :: acc)) := by
      change TM2.step addNatTM.m ⟨some 1, _, _⟩ = some ⟨some 1, _, _⟩
      simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma add_p2 (c : Bool) (xs ys acc : List Bool) :
    (flip bind addNatTM.step)^[max xs.length ys.length + 1]
      (some (mkAddCfg (some 2) c ys acc xs)) =
      some (mkAddCfg (some 3) false [] ((addBits c xs ys).reverse ++ acc) []) := by
  induction xs generalizing c ys acc with
  | nil =>
    induction ys generalizing c acc with
    | nil =>
      rw [List.length_nil, max_self, zero_add, Function.iterate_one, zz01]
      cases c <;>
        (change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 3, _, _⟩
         simp [addNatTM, addBits, TM2.step, TM2.stepAux]
         funext i; fin_cases i <;> simp)
    | cons y ys ihy =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c (y :: ys) acc []) =
          some (mkAddCfg (some 2) (y && c) ys (xor y c :: acc) []) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_nil, List.length_cons, Nat.zero_max, Function.iterate_succ_apply,
        zz01, hstep]
      have hrec := ihy (y && c) (xor y c :: acc)
      rw [List.length_nil, Nat.zero_max] at hrec
      rw [hrec, addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c [] acc (x :: xs)) =
          some (mkAddCfg (some 2) (x && c) [] (xor x c :: acc) xs) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_nil, Nat.max_zero, Function.iterate_succ_apply,
        zz01, hstep]
      have hrec := ihx (x && c) [] (xor x c :: acc)
      rw [List.length_nil, Nat.max_zero] at hrec
      rw [hrec, addBits, List.reverse_cons, List.append_assoc, List.singleton_append]
    | cons y ys =>
      have hstep : addNatTM.step (mkAddCfg (some 2) c (y :: ys) acc (x :: xs)) =
          some (mkAddCfg (some 2) ((x && y) || (x && c) || (y && c)) ys
            (xor (xor x y) c :: acc) xs) := by
        change TM2.step addNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [addNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply,
        zz01, hstep, ihx, addBits, List.reverse_cons, List.append_assoc,
        List.singleton_append]

private lemma add_p3 (zs acc : List Bool) :
    (flip bind addNatTM.step)^[zs.length + 1] (some (mkAddCfg (some 3) false acc zs [])) =
      some (mkAddCfg none false (zs.reverse ++ acc) [] []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, zz01]
    change TM2.step addNatTM.m ⟨some 3, _, _⟩ = some ⟨none, _, _⟩
    simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : addNatTM.step (mkAddCfg (some 3) false acc (b :: zs) []) =
        some (mkAddCfg (some 3) false (b :: acc) zs []) := by
      change TM2.step addNatTM.m ⟨some 3, _, _⟩ = some ⟨some 3, _, _⟩
      simp only [addNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma addBits_length_le (c : Bool) (xs ys : List Bool) :
    (addBits c xs ys).length ≤ max xs.length ys.length + 1 := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addBits]
    | cons y ys ihy =>
      have h1 := ihy (y && c)
      simp only [addBits, List.length_nil, List.length_cons, Nat.zero_max] at h1 ⊢
      omega
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have h1 := ihx (x && c) []
      simp only [addBits, List.length_cons, List.length_nil, Nat.max_zero] at h1 ⊢
      omega
    | cons y ys =>
      have h1 := ihx ((x && y) || (x && c) || (y && c)) ys
      simp only [addBits, List.length_cons, Nat.succ_max_succ]
      omega

theorem isPolyTime_addNat : IsPolyTime (fun p : ℕ × ℕ => p.1 + p.2) := by
  refine ⟨{
    tm := addNatTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 5
    outputsFun := fun ⟨a, b⟩ => ?_
  }⟩
  let A := encodeNat a
  let B := encodeNat b
  let S := addBits false A B
  change TM2OutputsInTime addNatTM (List.map (Equiv.refl Bool).invFun (delimit A ++ B))
    (some (List.map (Equiv.refl Bool).invFun (encodeNat (a + b))))
    ((Polynomial.C 4 * Polynomial.X + Polynomial.C 5).eval (delimit A ++ B).length)
  rw [encodeNat_add]
  simp only [Equiv.refl, List.map_id]
  have hinit : initList addNatTM (delimit A ++ B) = mkAddCfg (some 0) false (delimit A ++ B) [] [] := by
    dsimp [initList, mkAddCfg, addNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hhalt : mkAddCfg none false S [] [] = haltList addNatTM S := by
    dsimp [haltList, mkAddCfg, addNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp0 := add_p0 A B []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := add_p1 A.reverse B []
  rw [List.reverse_reverse, List.append_nil] at hp1
  have hp2 := add_p2 false A B []
  rw [List.append_nil] at hp2
  have hp3 := add_p3 S.reverse []
  rw [List.reverse_reverse, List.append_nil, hhalt] at hp3
  let e01 := EvalsTo.trans addNatTM.step _ _ _
    ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
  let e23 := EvalsTo.trans addNatTM.step _ _ _
    ⟨max A.length B.length + 1, hp2⟩ ⟨S.reverse.length + 1, hp3⟩
  let eAll := EvalsTo.trans addNatTM.step _ _ _ e01 e23
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e01, e23, EvalsTo.trans]
  have hSlen : S.length ≤ max A.length B.length + 1 := addBits_length_le false A B
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

private abbrev bitsMSBTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop 0 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push 1 (fun _ => false)
          (.push 1 (fun v => v.getD false)
            (.push 1 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => ()))))))
        .halt)

private abbrev mkMSB (l : Option Unit) (s0 s1 : List Bool) : bitsMSBTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma msb_eval (xs : List Bool) (acc : List Bool) :
    (flip bind bitsMSBTM.step)^[xs.length + 1] (some (mkMSB (some ()) xs acc)) =
      some (mkMSB none [] (bitEncode xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, zz01]
    change TM2.step bitsMSBTM.m ⟨some (), none, _⟩ = some ⟨none, none, _⟩
    simp only [bitsMSBTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, List.reverse_nil, bitEncode_nil, List.nil_append,
      Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : bitsMSBTM.step (mkMSB (some ()) (b :: xs) acc) =
        some (mkMSB (some ()) xs ([true, b, false] ++ acc)) := by
      change TM2.step bitsMSBTM.m ⟨some (), none, _⟩ = some ⟨some (), none, _⟩
      simp only [bitsMSBTM, TM2.step, TM2.stepAux, ↓reduceIte, List.head?_cons, Option.isSome_some,
        Bool.cond_true, List.tail_cons, Option.getD_some, List.cons_append, List.nil_append,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep, ih,
      List.reverse_cons, bitEncode_append, List.append_assoc, bitEncode_singleton]
    rfl

theorem isPolyTime_bitsMSB : IsPolyTime (fun n : ℕ => (encodeNat n).reverse) := by
  refine ⟨{
    tm := bitsMSBTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 1
    outputsFun := fun n => ?_
  }⟩
  let X := encodeNat n
  change TM2OutputsInTime bitsMSBTM (List.map (Equiv.refl Bool).invFun X)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode X.reverse)))
    ((Polynomial.X + Polynomial.C 1).eval X.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList bitsMSBTM X = mkMSB (some ()) X [] := rfl
  have hhalt : mkMSB none [] (bitEncode X.reverse) = haltList bitsMSBTM (bitEncode X.reverse) := by
    dsimp [haltList, mkMSB, bitsMSBTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp := msb_eval X []
  rw [List.append_nil, hhalt] at hp
  refine ⟨⟨X.length + 1, by rw [hinit]; exact hp⟩, ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  omega

private def ofBitsMSB (bs : List Bool) : ℕ :=
  bs.foldl (fun q bit => 2 * q + bit.toNat) 0

private lemma foldl_horner_mul (a : ℕ) (bs : List Bool) (q : ℕ) :
    bs.foldl (fun acc bit => (acc + acc) + (if bit then a else 0)) (a * q) =
      a * bs.foldl (fun r bit => 2 * r + bit.toNat) q := by
  induction bs generalizing q with
  | nil => rfl
  | cons bit bs ih =>
    simp only [List.foldl_cons]
    have hstep : (a * q + a * q) + (if bit then a else 0) = a * (2 * q + bit.toNat) := by
      cases bit <;> simp <;> ring
    rw [hstep, ih]

private lemma ofBitsMSB_reverse (bs : List Bool) : ofBitsMSB bs.reverse = ofBitsLE bs := by
  unfold ofBitsMSB
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, ofBitsLE]
    omega

private lemma ofBitsMSB_lt_two_pow (bs : List Bool) : ofBitsMSB bs < 2 ^ bs.length := by
  unfold ofBitsMSB
  have hgen : ∀ (xs : List Bool) (q : ℕ), q < 2 ^ 0 →
      xs.foldl (fun r bit => 2 * r + bit.toNat) q < 2 ^ xs.length := by
    intro xs
    have haux : ∀ (ys : List Bool) (k q : ℕ), q < 2 ^ k →
        ys.foldl (fun r bit => 2 * r + bit.toNat) q < 2 ^ (k + ys.length) := by
      intro ys
      induction ys with
      | nil => intro k q hq; simpa using hq
      | cons b ys ih =>
        intro k q hq
        simp only [List.foldl_cons, List.length_cons]
        have hb : b.toNat ≤ 1 := by cases b <;> decide
        have hq' : 2 * q + b.toNat < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        have hrec := ih (k + 1) (2 * q + b.toNat) hq'
        have heq : k + 1 + ys.length = k + (ys.length + 1) := by omega
        rwa [heq] at hrec
    intro q hq
    simpa using haux xs 0 q hq
  exact hgen bs 0 (by decide)

theorem isPolyTime_mulNat : IsPolyTime (fun p : ℕ × ℕ => p.1 * p.2) := by
  have hAcc2 : IsPolyTime (fun q : (ℕ × ℕ) × Bool => q.1.2 + q.1.2) :=
    zz00
      (zz02
        (zz00 isPolyTime_fst isPolyTime_snd)
        (zz00 isPolyTime_fst isPolyTime_snd))
      isPolyTime_addNat
  have hAddA : IsPolyTime (fun q : (ℕ × ℕ) × Bool => if q.2 then q.1.1 else 0) :=
    isPolyTime_ite isPolyTime_snd
      (zz00 isPolyTime_fst isPolyTime_fst)
      (isPolyTime_const 0)
  have hStep : IsPolyTime
      (fun q : (ℕ × ℕ) × Bool => (q.1.2 + q.1.2) + (if q.2 then q.1.1 else 0)) :=
    zz00 (zz02 hAcc2 hAddA) isPolyTime_addNat
  have hFold : IsPolyTime (fun p : ℕ × List Bool =>
      p.2.foldl (fun acc bit => (acc + acc) + (if bit then p.1 else 0)) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const 0) hStep Polynomial.X ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    have hval : done.foldl (fun acc bit => (acc + acc) + (if bit then a else 0)) 0 =
        a * ofBitsMSB done := by
      simpa [ofBitsMSB] using foldl_horner_mul a done 0
    rw [hval, bitEncode_nat_eq]
    apply encodeNat_length_le_of_lt_two_pow
    simp only [Polynomial.eval_X]
    have ha : a < 2 ^ (encodeNat a).length := by
      have h1 := ofBitsLE_lt_two_pow (encodeNat a)
      rwa [ofBitsLE_encodeNat] at h1
    have hd : ofBitsMSB done < 2 ^ done.length := ofBitsMSB_lt_two_pow done
    have hmul : a * ofBitsMSB done < 2 ^ ((encodeNat a).length + done.length) := by
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul'' ha hd
    have hlen : (encodeNat a).length + done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      simp only [N, bitEncode_pair, bitEncode_nat_eq, List.length_append, length_delimit]
      omega
    exact lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by decide : 0 < 2) hlen)
  have hMSB2 := zz00 (isPolyTime_snd (α := ℕ) (β := ℕ)) isPolyTime_bitsMSB
  have hPrep : IsPolyTime (fun p : ℕ × ℕ => (p.1, (encodeNat p.2).reverse)) :=
    zz02 isPolyTime_fst hMSB2
  have hComp := zz00 hPrep hFold
  have heq : (fun p : ℕ × ℕ =>
      ((encodeNat p.2).reverse).foldl (fun acc bit => (acc + acc) + (if bit then p.1 else 0)) 0) =
      (fun p : ℕ × ℕ => p.1 * p.2) := by
    funext ⟨a, b⟩
    have h1 := foldl_horner_mul a (encodeNat b).reverse 0
    rw [Nat.mul_zero] at h1
    rw [h1, show (encodeNat b).reverse.foldl (fun r bit => 2 * r + bit.toNat) 0 =
      ofBitsMSB (encodeNat b).reverse from rfl, ofBitsMSB_reverse, ofBitsLE_encodeNat]
  exact heq ▸ hComp

private def leBits : Bool → List Bool → List Bool → Bool
  | res, [], [] => res
  | res, x :: xs, [] => leBits (if x == false then res else false) xs []
  | res, [], y :: ys => leBits (if false == y then res else y) [] ys
  | res, x :: xs, y :: ys => leBits (if x == y then res else y) xs ys

private lemma leBits_spec (xs ys : List Bool) :
    leBits true xs ys = decide (ofBitsLE xs ≤ ofBitsLE ys) ∧
      leBits false xs ys = decide (ofBitsLE xs < ofBitsLE ys) := by
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => simp [leBits, ofBitsLE]
    | cons y ys ihy =>
      obtain ⟨ht, hf⟩ := ihy
      cases y
      · rw [leBits, leBits]; change leBits true [] ys = _ ∧ leBits false [] ys = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits true [] ys = _ ∧ leBits true [] ys = _; rw [ht]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
  | cons x xs ihx =>
    cases ys with
    | nil =>
      obtain ⟨ht, hf⟩ := ihx []
      cases x
      · rw [leBits, leBits]; change leBits true xs [] = _ ∧ leBits false xs [] = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits false xs [] = _ ∧ leBits false xs [] = _; rw [hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
    | cons y ys =>
      obtain ⟨ht, hf⟩ := ihx ys
      cases x <;> cases y
      · rw [leBits, leBits]; change leBits true xs ys = _ ∧ leBits false xs ys = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits true xs ys = _ ∧ leBits true xs ys = _; rw [ht]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits false xs ys = _ ∧ leBits false xs ys = _; rw [hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩
      · rw [leBits, leBits]; change leBits true xs ys = _ ∧ leBits false xs ys = _; rw [ht, hf]
        dsimp only [ofBitsLE, Bool.toNat, cond]
        exact ⟨decide_eq_decide.mpr (by omega), decide_eq_decide.mpr (by omega)⟩

private abbrev leNatTM : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool × Option Bool × Bool
  initialState := (none, none, true)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.getD false)
          (.pop 0 (fun v o => (o, v.2.1, v.2.2))
            (.push 1 (fun v => v.1.getD false)
              (.load (fun _ => (none, none, true)) (.goto (fun _ => 0)))))
          (.load (fun _ => (none, none, true)) (.goto (fun _ => 1))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2.1, v.2.2))
        (.branch (fun v => v.1.isSome)
          (.push 2 (fun v => v.1.getD false)
            (.load (fun _ => (none, none, true)) (.goto (fun _ => 1))))
          (.goto (fun _ => 2)))
    | 2 =>
      .pop 2 (fun v ox => (ox, v.2.1, v.2.2))
        (.pop 0 (fun v oy => (v.1, oy, v.2.2))
          (.branch (fun v => v.1.isSome || v.2.1.isSome)
            (.load (fun v =>
              let x := v.1.getD false
              let y := v.2.1.getD false
              (none, none, if x == y then v.2.2 else y))
              (.goto (fun _ => 2)))
            (.push 0 (fun v => v.2.2)
              (.load (fun _ => (none, none, true)) .halt))))

private abbrev mkLeCfg (l : Option (Fin 3)) (res : Bool) (s0 s1 s2 : List Bool) : leNatTM.Cfg :=
  ⟨l, (none, none, res), fun i => if i = 0 then s0 else if i = 1 then s1 else s2⟩

private lemma le_p0 (xs rest acc : List Bool) :
    (flip bind leNatTM.step)^[xs.length + 1]
      (some (mkLeCfg (some 0) true (delimit xs ++ rest) acc [])) =
      some (mkLeCfg (some 1) true rest (xs.reverse ++ acc) []) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, zz01]
    change TM2.step leNatTM.m ⟨some 0, _, _⟩ = some ⟨some 1, _, _⟩
    simp only [leNatTM, delimit, List.singleton_append, TM2.step, TM2.stepAux, ↓reduceIte,
      List.head?_cons, Option.getD_some, Bool.cond_false, List.tail_cons, Option.some.injEq,
      TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b xs ih =>
    have hstep : leNatTM.step (mkLeCfg (some 0) true (delimit (b :: xs) ++ rest) acc []) =
        some (mkLeCfg (some 0) true (delimit xs ++ rest) (b :: acc) []) := by
      change TM2.step leNatTM.m ⟨some 0, _, _⟩ = some ⟨some 0, _, _⟩
      simp only [leNatTM, delimit, List.cons_append, TM2.step, TM2.stepAux, Function.update_self,
        ↓reduceIte, List.head?_cons, Option.getD_some, Bool.cond_true, List.tail_cons,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma le_p1 (zs s0 acc : List Bool) :
    (flip bind leNatTM.step)^[zs.length + 1] (some (mkLeCfg (some 1) true s0 zs acc)) =
      some (mkLeCfg (some 2) true s0 [] (zs.reverse ++ acc)) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, zz01]
    change TM2.step leNatTM.m ⟨some 1, _, _⟩ = some ⟨some 2, _, _⟩
    simp only [leNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, List.reverse_nil,
      List.nil_append, Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
    funext i; fin_cases i <;> simp
  | cons b zs ih =>
    have hstep : leNatTM.step (mkLeCfg (some 1) true s0 (b :: zs) acc) =
        some (mkLeCfg (some 1) true s0 zs (b :: acc)) := by
      change TM2.step leNatTM.m ⟨some 1, _, _⟩ = some ⟨some 1, _, _⟩
      simp only [leNatTM, TM2.step, TM2.stepAux, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        List.head?_cons, Option.isSome_some, Bool.cond_true, List.tail_cons, Option.getD_some,
        Option.some.injEq, TM2.Cfg.mk.injEq, true_and]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply, zz01, hstep, ih,
      List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma le_p2 (res : Bool) (xs ys : List Bool) :
    (flip bind leNatTM.step)^[max xs.length ys.length + 1]
      (some (mkLeCfg (some 2) res ys [] xs)) =
      some (mkLeCfg none true [leBits res xs ys] [] []) := by
  induction xs generalizing res ys with
  | nil =>
    induction ys generalizing res with
    | nil =>
      rw [List.length_nil, max_self, zero_add, Function.iterate_one, zz01]
      change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨none, _, _⟩
      simp [leNatTM, leBits, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    | cons y ys ihy =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res (y :: ys) [] []) =
          some (mkLeCfg (some 2) (if false == y then res else y) ys [] []) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_nil, List.length_cons, Nat.zero_max, Function.iterate_succ_apply,
        zz01, hstep]
      have hrec := ihy (if false == y then res else y)
      rw [List.length_nil, Nat.zero_max] at hrec
      rw [hrec, leBits]
  | cons x xs ihx =>
    cases ys with
    | nil =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res [] [] (x :: xs)) =
          some (mkLeCfg (some 2) (if x == false then res else false) [] [] xs) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_nil, Nat.max_zero, Function.iterate_succ_apply,
        zz01, hstep]
      have hrec := ihx (if x == false then res else false) []
      rw [List.length_nil, Nat.max_zero] at hrec
      rw [hrec, leBits]
    | cons y ys =>
      have hstep : leNatTM.step (mkLeCfg (some 2) res (y :: ys) [] (x :: xs)) =
          some (mkLeCfg (some 2) (if x == y then res else y) ys [] xs) := by
        change TM2.step leNatTM.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
        simp [leNatTM, TM2.step, TM2.stepAux]
        funext i; fin_cases i <;> simp
      rw [List.length_cons, List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply,
        zz01, hstep, ihx, leBits]

theorem isPolyTime_leNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := by
  refine ⟨{
    tm := leNatTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 3
    outputsFun := fun ⟨a, b⟩ => ?_
  }⟩
  let A := encodeNat a
  let B := encodeNat b
  change TM2OutputsInTime leNatTM (List.map (Equiv.refl Bool).invFun (delimit A ++ B))
    (some (List.map (Equiv.refl Bool).invFun [decide (a ≤ b)]))
    ((Polynomial.C 3 * Polynomial.X + Polynomial.C 3).eval (delimit A ++ B).length)
  simp only [Equiv.refl, List.map_id]
  have hspec : leBits true A B = decide (a ≤ b) := by
    rw [(leBits_spec A B).1, ofBitsLE_encodeNat, ofBitsLE_encodeNat]
  rw [← hspec]
  have hinit : initList leNatTM (delimit A ++ B) = mkLeCfg (some 0) true (delimit A ++ B) [] [] := by
    dsimp [initList, mkLeCfg, leNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hhalt : mkLeCfg none true [leBits true A B] [] [] = haltList leNatTM [leBits true A B] := by
    dsimp [haltList, mkLeCfg, leNatTM]; congr 1; funext i; fin_cases i <;> rfl
  have hp0 := le_p0 A B []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := le_p1 A.reverse B []
  rw [List.reverse_reverse, List.append_nil] at hp1
  have hp2 := le_p2 true A B
  rw [hhalt] at hp2
  let e01 := EvalsTo.trans leNatTM.step _ _ _ ⟨A.length + 1, hp0⟩ ⟨A.reverse.length + 1, hp1⟩
  let eAll := EvalsTo.trans leNatTM.step _ _ _ e01 ⟨max A.length B.length + 1, hp2⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, e01, EvalsTo.trans]
  simp only [List.length_reverse, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

private lemma foldl_add_eq_sum (xs : List ℕ) (acc : ℕ) :
    xs.foldl (· + ·) acc = acc + xs.sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.sum_cons, ih]
    omega

theorem isPolyTime_listSum : IsPolyTime (fun xs : List ℕ => xs.sum) := by
  let B : Polynomial ℕ := Polynomial.C 2 * Polynomial.X
  have hStep : IsPolyTime (fun q : (Bool × ℕ) × ℕ => q.1.2 + q.2) :=
    zz00
      (zz02 (zz00 isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
      isPolyTime_addNat
  have hFold : IsPolyTime (fun p : Bool × List ℕ => p.2.foldl (· + ·) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const 0) hStep B ?_
    intro a done rem
    rw [foldl_add_eq_sum, zero_add, bitEncode_nat_eq]
    let N := (bitEncode (a, done ++ rem)).length
    apply encodeNat_length_le_of_lt_two_pow
    simp only [B, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hrem_le : (bitEncode (done ++ rem)).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append]; omega
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1; omega
    have hsum_le : ∀ sub : List ℕ, (∀ g ∈ sub, g < 2 ^ N) → sub.sum ≤ sub.length * 2 ^ N := by
      intro sub hsub
      induction sub with
      | nil => simp
      | cons g sub ih =>
        rw [List.sum_cons, List.length_cons, Nat.succ_mul]
        have hg1 := hsub g List.mem_cons_self
        have hg2 := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        omega
    have helem : ∀ g ∈ done, g < 2 ^ N := by
      intro g hg
      have hg_len : (encodeNat g).length ≤ N :=
        le_trans (elem_bitEncode_le_list_bitEncode (List.mem_append_left _ hg)) hrem_le
      have hg_lt := ofBitsLE_lt_two_pow (encodeNat g)
      rw [ofBitsLE_encodeNat] at hg_lt
      exact lt_of_lt_of_le hg_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hg_len)
    have h1 : done.sum ≤ done.length * 2 ^ N := hsum_le done helem
    have h2 : done.length < 2 ^ N := lt_of_le_of_lt hdone_len Nat.lt_two_pow_self
    have h3 : done.length * 2 ^ N < 2 ^ N * 2 ^ N :=
      Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by decide : 0 < 2))
    rw [show 2 * N = N + N by omega, Nat.pow_add]
    exact lt_of_le_of_lt h1 h3
  have hPair : IsPolyTime (fun xs : List ℕ => (false, xs)) :=
    zz02 (isPolyTime_const false) isPolyTime_id
  have hComp := zz00 hPair hFold
  have heq : (fun xs : List ℕ => xs.foldl (· + ·) 0) = List.sum := by
    funext xs; rw [foldl_add_eq_sum, zero_add]
  exact heq ▸ hComp

theorem isPolyTime_listLength {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => xs.length) := by
  have h1 : IsPolyTime (fun xs : List α => (xs.map (fun _ => (1 : ℕ))).sum) :=
    zz00 (isPolyTime_map (isPolyTime_const (1 : ℕ))) isPolyTime_listSum
  have heq : (fun xs : List α => (xs.map (fun _ => (1 : ℕ))).sum) = List.length := by
    funext xs
    induction xs with
    | nil => rfl
    | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  exact heq ▸ h1

private def unaryBlocks : ℕ → List Bool
  | 0 => []
  | m + 1 => true :: true :: false :: unaryBlocks m

private abbrev unarySuccTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m _ :=
    .pop 0 (fun _ o => o)
      (.branch (fun v => v.isSome)
        (.push 1 (fun _ => false)
          (.push 1 (fun _ => true)
            (.push 1 (fun _ => true)
              (.load (fun _ => none) (.goto (fun _ => ()))))))
        (.push 1 (fun _ => false)
          (.push 1 (fun _ => true)
            (.push 1 (fun _ => true)
              (.load (fun _ => none) .halt)))))

private abbrev mkUSCfg (l : Option Unit) (s0 s1 : List Bool) : unarySuccTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma encodeNat_two_pow (m : ℕ) :
    encodeNat (2 ^ m) = List.replicate m false ++ [true] := by
  apply encodeNat_eq_of_ofBitsLE
  · right
    rw [getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  · rw [ofBitsLE_replicate_false_append, ofBitsLE, ofBitsLE, Bool.toNat_true, mul_zero, add_zero,
      mul_one]

private abbrev pow2LenTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 => .push 1 (fun _ => true) (.goto (fun _ => 1))
    | 1 =>
      .pop 0 (fun _ o => o)
        (.branch (fun v => v.isSome)
          (.pop 0 (fun _ _ => none)
            (.pop 0 (fun _ _ => none)
              (.push 1 (fun _ => false) (.goto (fun _ => 1)))))
          .halt)

private abbrev mkPow2Cfg (l : Option (Fin 2)) (s0 s1 : List Bool) : pow2LenTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

def revPows : ℕ → List ℕ
  | 0 => []
  | k + 1 => 2 ^ k :: revPows k

private lemma foldl_build_revPows (bs : List Bool) :
    bs.foldl (fun st _ => (st.1 + st.1, [st.1] ++ st.2)) ((1 : ℕ), ([] : List ℕ)) =
      (2 ^ bs.length, revPows bs.length) := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, List.length_append,
      List.length_singleton, revPows, List.singleton_append, Nat.pow_succ]
    congr 1
    omega

private lemma bitEncode_revPows_len (k N : ℕ) (hk : k ≤ N) :
    (bitEncode (revPows k)).length ≤ k * (2 * N + 3) := by
  induction k with
  | zero => simp [revPows, bitEncode_nil]
  | succ k ih =>
    rw [revPows, bitEncode_cons, List.length_append, length_delimit, bitEncode_nat_eq,
      encodeNat_two_pow, List.length_append, List.length_replicate, List.length_singleton,
      Nat.succ_mul]
    have h1 := ih (by omega)
    nlinarith

theorem isPolyTime_powersDesc : IsPolyTime (fun n : ℕ => revPows (encodeNat n).length) := by
  let B : Polynomial ℕ :=
    (Polynomial.X + Polynomial.C 1) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 3)
  have hDouble : IsPolyTime (fun q : (Bool × (ℕ × List ℕ)) × Bool => q.1.2.1 + q.1.2.1) :=
    zz00
      (zz02
        (zz00 (zz00 isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (zz00 (zz00 isPolyTime_fst isPolyTime_snd) isPolyTime_fst))
      isPolyTime_addNat
  have hCons : IsPolyTime (fun q : (Bool × (ℕ × List ℕ)) × Bool => [q.1.2.1] ++ q.1.2.2) :=
    zz00
      (zz02
        (zz00
          (zz00 (zz00 isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
          isPolyTime_singleton)
        (zz00 (zz00 isPolyTime_fst isPolyTime_snd) isPolyTime_snd))
      isPolyTime_append
  have hStep := zz02 hDouble hCons
  have hFold : IsPolyTime (fun p : Bool × List Bool =>
      p.2.foldl (fun st _ => (st.1 + st.1, [st.1] ++ st.2)) ((1 : ℕ), ([] : List ℕ))) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((1 : ℕ), ([] : List ℕ))) hStep B ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    rw [foldl_build_revPows, bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq,
      encodeNat_two_pow, List.length_append, List.length_replicate, List.length_singleton]
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hrev := bitEncode_revPows_len done.length N hdone_len
    have hmul : done.length * (2 * N + 3) ≤ N * (2 * N + 3) :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hPrep : IsPolyTime (fun n : ℕ => (false, (encodeNat n).reverse)) :=
    zz02 (isPolyTime_const false) isPolyTime_bitsMSB
  have hComp := zz00 (zz00 hPrep hFold) isPolyTime_snd
  have heq : (fun n : ℕ =>
      (((encodeNat n).reverse).foldl (fun st _ => (st.1 + st.1, [st.1] ++ st.2))
        ((1 : ℕ), ([] : List ℕ))).2) =
      (fun n : ℕ => revPows (encodeNat n).length) := by
    funext n
    rw [foldl_build_revPows, List.length_reverse]
  exact heq ▸ hComp


theorem tm2CompPoly {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ}
    (hf : Nonempty (TM2ComputableInPolyTime ea eb f))
    (hg : Nonempty (TM2ComputableInPolyTime eb ec g)) :
    Nonempty (TM2ComputableInPolyTime ea ec (fun x => g (f x))) := by
  rcases hf with ⟨Mf⟩
  rcases hg with ⟨Mg⟩
  let C : CompData := {
    tmF := Mf.tm
    tmG := Mg.tm
    outF := Mf.outputAlphabet
    inG := Mg.inputAlphabet
  }
  let Bf : ℕ := maxPushes C.tmF
  let polyY : Polynomial ℕ := Polynomial.X + Mf.time * Polynomial.C Bf
  let totalTime : Polynomial ℕ :=
    Mf.time + Polynomial.C 2 * polyY + Polynomial.C 2 + Mg.time.comp polyY
  have hout : ∀ x : α, Nonempty (TM2OutputsInTime C.cTM
      (List.map Mf.inputAlphabet.invFun (ea x))
      (some (List.map Mg.outputAlphabet.invFun (ec (g (f x)))))
      (totalTime.eval (ea x).length)) := fun x => by
    let L : List Bool := ea x
    let Y : List Bool := eb (f x)
    let Z : List Bool := ec (g (f x))
    change Nonempty (TM2OutputsInTime C.cTM (L.map Mf.inputAlphabet.invFun)
      (some (Z.map Mg.outputAlphabet.invFun)) (totalTime.eval L.length))
    have hMf_out : TM2OutputsInTime C.tmF (L.map Mf.inputAlphabet.invFun)
        (some (Y.map C.outF.invFun)) (Mf.time.eval L.length) := Mf.outputsFun x
    have hMg_out : TM2OutputsInTime C.tmG (Y.map C.inG.invFun)
        (some (Z.map Mg.outputAlphabet.invFun)) (Mg.time.eval Y.length) := Mg.outputsFun (f x)
    have hY_len : Y.length ≤ L.length + hMf_out.steps * Bf := by
      have hlen1 := evals_stk_length_le C.tmF hMf_out.steps _ _ hMf_out.evals_in_steps C.tmF.k₁
      rw [haltList_stk_k1, List.length_map] at hlen1
      have hlen0 := initList_stk_length_le C.tmF (L.map Mf.inputAlphabet.invFun) C.tmF.k₁
      rw [List.length_map] at hlen0
      exact le_trans hlen1 (Nat.add_le_add_right hlen0 _)
    have hY_poly : Y.length ≤ polyY.eval L.length := by
      have h1 : hMf_out.steps * Bf ≤ Mf.time.eval L.length * Bf :=
        Nat.mul_le_mul_right Bf hMf_out.steps_le_m
      simp only [polyY, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_C]
      omega
    have hMg_steps_le : hMg_out.steps ≤ (Mg.time.comp polyY).eval L.length := by
      rw [Polynomial.eval_comp]
      exact le_trans hMg_out.steps_le_m (poly_eval_mono Mg.time hY_poly)
    have hinit_eq : initList C.cTM (L.map Mf.inputAlphabet.invFun) =
        C.embedF (Sum.inl 0) none C.tmG.initialState
          (initList C.tmF (L.map Mf.inputAlphabet.invFun)) := by
      dsimp [CompData.embedF, CompData.mkCfg, initList, CompData.cTM]
      congr 1; funext k; rcases k with (_ | kf | _)
      · simp
      · by_cases hkf : kf = C.tmF.k₀
        · subst hkf; simp
        · simp [hkf]
      · simp
    have hp0 := comp_sim_tmF C none C.tmG.initialState hMf_out.steps _ _ hMf_out.evals_in_steps
    let c1 := C.embedF (Sum.inl 0) none C.tmG.initialState
      (haltList C.tmF (Y.map C.outF.invFun))
    have hc1_eq : c1 = C.mkCfg (some (Sum.inl 0)) C.initVar c1.stk := rfl
    have hc1_kf1 : c1.stk (Sum.inr (Sum.inl C.tmF.k₁)) = Y.map C.outF.invFun := by
      dsimp [c1, CompData.embedF]; simp [haltList]
    obtain ⟨S₁, hp1, hS1_kf1, hS1_0, hS1_other⟩ := comp_phase0 C Y c1.stk hc1_kf1
    have hc1_0 : c1.stk (Sum.inl ()) = [] := rfl
    rw [hc1_0, List.append_nil] at hS1_0
    obtain ⟨S₂, hp2, hS2_0, hS2_kg0, hS2_other⟩ := comp_phase1 C Y.reverse S₁ hS1_0
    have hS1_kg0 : S₁ (Sum.inr (Sum.inr C.tmG.k₀)) = [] := by
      rw [hS1_other _ (by simp) (by simp)]; rfl
    rw [List.reverse_reverse, hS1_kg0, List.append_nil] at hS2_kg0
    have hcfg3_eq : C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂ =
        C.embedG none C.tmF.initialState (initList C.tmG (Y.map C.inG.invFun)) := by
      dsimp [CompData.embedG, CompData.mkCfg, CompData.initVar, initList]
      congr 1; funext k; rcases k with (_ | kf | kg)
      · simp [hS2_0]
      · simp only [CompData.mergeG]
        rw [hS2_other _ (by simp) (by simp)]
        by_cases hkf1 : kf = C.tmF.k₁
        · subst hkf1; exact hS1_kf1
        · rw [hS1_other _ (by simp [hkf1]) (by simp)]
          dsimp [c1, CompData.embedF, haltList]; simp [hkf1]
      · by_cases hkg0 : kg = C.tmG.k₀
        · subst hkg0; simp [hS2_kg0]
        · simp only [CompData.mergeG, hkg0, ↓reduceDIte]
          rw [hS2_other _ (by simp) (by simp [hkg0]), hS1_other _ (by simp) (by simp)]
          rfl
    have hp3 := comp_sim_tmG C none C.tmF.initialState hMg_out.steps _ _ hMg_out.evals_in_steps
    have hhalt_eq : C.embedG none C.tmF.initialState
        (haltList C.tmG (Z.map Mg.outputAlphabet.invFun)) =
        haltList C.cTM (Z.map Mg.outputAlphabet.invFun) := by
      dsimp [CompData.embedG, CompData.mkCfg, haltList, CompData.cTM]
      congr 1; funext k; rcases k with (_ | _ | kg)
      · simp
      · simp
      · by_cases hkg1 : kg = C.tmG.k₁
        · subst hkg1; simp
        · simp [hkg1]
    let e0 : EvalsTo C.cTM.step (initList C.cTM (L.map Mf.inputAlphabet.invFun)) (some c1) :=
      ⟨hMf_out.steps, by rw [hinit_eq]; exact hp0⟩
    let e1 : EvalsTo C.cTM.step c1
        (some (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)) :=
      EvalsTo.trans C.cTM.step _ _ _
        ⟨Y.length + 1, by rw [hc1_eq]; exact hp1⟩
        ⟨Y.reverse.length + 1, hp2⟩
    let e2 : EvalsTo C.cTM.step (C.mkCfg (some (Sum.inr (Sum.inr C.tmG.main))) C.initVar S₂)
        (some (haltList C.cTM (Z.map Mg.outputAlphabet.invFun))) :=
      ⟨hMg_out.steps, by rw [hcfg3_eq, ← hhalt_eq]; exact hp3⟩
    let eAll := EvalsTo.trans C.cTM.step _ _ _ e0 (EvalsTo.trans C.cTM.step _ _ _ e1 e2)
    refine ⟨⟨eAll, ?_⟩⟩
    dsimp only [eAll, e0, e1, e2, EvalsTo.trans]
    have hMf_le := hMf_out.steps_le_m
    simp only [List.length_reverse, totalTime, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C]
    omega
  exact ⟨{
    tm := C.cTM
    inputAlphabet := Mf.inputAlphabet
    outputAlphabet := Mg.outputAlphabet
    time := totalTime
    outputsFun := fun x => Classical.choice (hout x)
  }⟩

end PolyTimeLib

namespace PolyTimeRatLib

open LocalBitstring LocalBitstring.BitstringEncoding LocalBitstring.ComplexityTheory
open Computability Turing StateTransition BigOperators
open PolyTimeLib

theorem isPolyTime_mapCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → List β} {g : α × β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (f x).map fun b => g (x, b)) := by
  have h1 : IsPolyTime (fun x => (x, f x)) := zz02 isPolyTime_id hf
  have h2 : IsPolyTime (fun x => (f x).map fun b => (x, b)) :=
    zz00 h1 isPolyTime_distribRight
  have h3 : IsPolyTime (fun x => ((f x).map fun b => (x, b)).map g) :=
    zz00 h2 (isPolyTime_map hg)
  have heq : (fun x => ((f x).map fun b => (x, b)).map g) =
      (fun x => (f x).map fun b => g (x, b)) := by
    funext x; simp
  exact heq ▸ h3

theorem isPolyTime_flatMapCtx {α β γ : Type}
    [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → List β} {h : α × β → List γ}
    (hf : IsPolyTime f) (hh : IsPolyTime h) :
    IsPolyTime (fun x => (f x).flatMap fun b => h (x, b)) := by
  have h1 : IsPolyTime (fun x => (x, f x)) := zz02 isPolyTime_id hf
  have h2 : IsPolyTime (fun x => (f x).map fun b => (x, b)) :=
    zz00 h1 isPolyTime_distribRight
  have h3 : IsPolyTime (fun x => ((f x).map fun b => (x, b)).flatMap h) :=
    zz00 h2 (isPolyTime_flatMap hh)
  have heq : (fun x => ((f x).map fun b => (x, b)).flatMap h) =
      (fun x => (f x).flatMap fun b => h (x, b)) := by
    funext x; simp [List.flatMap_map]
  exact heq ▸ h3

theorem isPolyTime_not : IsPolyTime (fun b : Bool => !b) := by
  have h1 : IsPolyTime (fun b : Bool => if b then false else true) :=
    isPolyTime_ite isPolyTime_id (isPolyTime_const false) (isPolyTime_const true)
  have heq : (fun b : Bool => if b then false else true) = (fun b : Bool => !b) := by
    funext b; cases b <;> rfl
  exact heq ▸ h1

theorem isPolyTime_and : IsPolyTime (fun p : Bool × Bool => p.1 && p.2) := by
  have h1 : IsPolyTime (fun p : Bool × Bool => if p.1 then p.2 else false) :=
    isPolyTime_ite isPolyTime_fst isPolyTime_snd (isPolyTime_const false)
  have heq : (fun p : Bool × Bool => if p.1 then p.2 else false) = (fun p : Bool × Bool => p.1 && p.2) := by
    funext ⟨a, b⟩; cases a <;> rfl
  exact heq ▸ h1

theorem isPolyTime_or : IsPolyTime (fun p : Bool × Bool => p.1 || p.2) := by
  have h1 : IsPolyTime (fun p : Bool × Bool => if p.1 then true else p.2) :=
    isPolyTime_ite isPolyTime_fst (isPolyTime_const true) isPolyTime_snd
  have heq : (fun p : Bool × Bool => if p.1 then true else p.2) = (fun p : Bool × Bool => p.1 || p.2) := by
    funext ⟨a, b⟩; cases a <;> rfl
  exact heq ▸ h1

theorem isPolyTime_eqNat : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
  have h1 : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) :=
    zz00
      (zz02 isPolyTime_leNat
        (zz00 (zz02 isPolyTime_snd isPolyTime_fst) isPolyTime_leNat))
      isPolyTime_and
  have heq : (fun p : ℕ × ℕ => decide (p.1 ≤ p.2) && decide (p.2 ≤ p.1)) =
      (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
    funext ⟨a, b⟩
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, decide_false]
      by_cases hle : a ≤ b
      · have hgt : ¬ (b ≤ a) := fun hba => hab (Nat.le_antisymm hle hba)
        simp [hle, hgt]
      · simp [hle]
  exact heq ▸ h1

lemma encodeNat_length_mono {m n : ℕ} (h : m ≤ n) :
    (encodeNat m).length ≤ (encodeNat n).length := by
  rcases encodeNat_canonical m with hm0 | hmlast
  · rw [hm0]; simp
  · have h1 := two_pow_pred_le_of_getLast_true hmlast
    rw [ofBitsLE_encodeNat] at h1
    have h2 := ofBitsLE_lt_two_pow (encodeNat n)
    rw [ofBitsLE_encodeNat] at h2
    have hne : (encodeNat m).length ≠ 0 :=
      Nat.ne_of_gt (List.length_pos_iff.mpr (getLast?_ne_nil hmlast))
    have hlt : (encodeNat m).length - 1 < (encodeNat n).length :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt (le_trans h1 h) h2)
    omega

private def subStep (ab : ℕ × ℕ) (r p : ℕ) : ℕ :=
  if decide (ab.2 + (r + p) ≤ ab.1) then r + p else r

private lemma foldl_subStep_le (ab : ℕ × ℕ) (xs : List ℕ) (r : ℕ) (hr : r ≤ ab.1) :
    xs.foldl (subStep ab) r ≤ ab.1 := by
  induction xs generalizing r with
  | nil => exact hr
  | cons p xs ih =>
    simp only [List.foldl_cons]
    apply ih
    dsimp only [subStep]
    by_cases h : ab.2 + (r + p) ≤ ab.1 <;> simp [h, hr]; omega

private lemma foldl_subStep_gt (ab : ℕ × ℕ) (xs : List ℕ) (hgt : ab.1 < ab.2) :
    xs.foldl (subStep ab) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.foldl_cons, subStep]
    have hnot : ¬ (ab.2 + (0 + p) ≤ ab.1) := by omega
    simp only [Nat.zero_add]
    have hnot' : ¬ (ab.2 + p ≤ ab.1) := by omega
    simp [hnot', ih]

private lemma foldl_subStep_le_spec (ab : ℕ × ℕ) (hle : ab.2 ≤ ab.1) (k r : ℕ)
    (hlo : r ≤ ab.1 - ab.2) (hhi : ab.1 - ab.2 < r + 2 ^ k) :
    (revPows k).foldl (subStep ab) r = ab.1 - ab.2 := by
  induction k generalizing r with
  | zero =>
    simp only [revPows, List.foldl_nil]
    omega
  | succ k ih =>
    rw [revPows, List.foldl_cons]
    dsimp only [subStep]
    by_cases h : ab.2 + (r + 2 ^ k) ≤ ab.1
    · simp only [h, decide_true, ↓reduceIte]
      apply ih (r + 2 ^ k) (by omega)
      rw [Nat.pow_succ] at hhi
      omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih r hlo (by omega)

theorem isPolyTime_subNat : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2) := by
  have hCand : IsPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2 + q.2) :=
    zz00 (zz02 (zz00 isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
      isPolyTime_addNat
  have hCond : IsPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => decide (q.1.1.2 + (q.1.2 + q.2) ≤ q.1.1.1)) :=
    zz00
      (zz02
        (zz00
          (zz02 (zz00 (zz00 isPolyTime_fst isPolyTime_fst) isPolyTime_snd) hCand)
          isPolyTime_addNat)
        (zz00 (zz00 isPolyTime_fst isPolyTime_fst) isPolyTime_fst))
      isPolyTime_leNat
  have hStep : IsPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => subStep q.1.1 q.1.2 q.2) :=
    isPolyTime_ite hCond hCand (zz00 isPolyTime_fst isPolyTime_snd)
  have hFold : IsPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.2.foldl (subStep p.1) 0) := by
    refine isPolyTime_foldlCtx (isPolyTime_const 0) hStep Polynomial.X ?_
    intro ab done rem
    let N := (bitEncode (ab, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => subStep ab b g) 0 = done.foldl (subStep ab) 0 := rfl
    rw [hfold_eq]
    have hle : done.foldl (subStep ab) 0 ≤ ab.1 := foldl_subStep_le ab done 0 (Nat.zero_le _)
    have hlen1 : (bitEncode (done.foldl (subStep ab) 0)).length ≤ (encodeNat ab.1).length := by
      rw [bitEncode_nat_eq]; exact encodeNat_length_mono hle
    have hlen2 : (encodeNat ab.1).length ≤ (bitEncode ab).length := by
      rw [bitEncode_pair, bitEncode_nat_eq, List.length_append, length_delimit]; omega
    have hlen3 : (bitEncode ab).length ≤ N := by
      simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
    simp only [Polynomial.eval_X]
    omega
  have hPows : IsPolyTime (fun ab : ℕ × ℕ => revPows (encodeNat ab.1).length) :=
    zz00 (f := Prod.fst) (g := fun n : ℕ => revPows (encodeNat n).length)
      isPolyTime_fst isPolyTime_powersDesc
  have hPrep : IsPolyTime (fun ab : ℕ × ℕ => (ab, revPows (encodeNat ab.1).length)) :=
    zz02 isPolyTime_id hPows
  have hComp := zz00 hPrep hFold
  have heq : (fun ab : ℕ × ℕ => (revPows (encodeNat ab.1).length).foldl (subStep ab) 0) =
      (fun ab : ℕ × ℕ => ab.1 - ab.2) := by
    funext ⟨a, b⟩
    by_cases h : b ≤ a
    · apply foldl_subStep_le_spec (a, b) h _ 0 (Nat.zero_le _)
      rw [zero_add]
      have hlt := ofBitsLE_lt_two_pow (encodeNat a)
      rw [ofBitsLE_encodeNat] at hlt
      exact lt_of_le_of_lt (Nat.sub_le a b) hlt
    · have hgt : a < b := Nat.lt_of_not_ge h
      rw [foldl_subStep_gt (a, b) _ hgt, Nat.sub_eq_zero_of_le (le_of_lt hgt)]
  exact heq ▸ hComp

private def divModStep (b : ℕ) (qr : ℕ × ℕ) (p : ℕ) : ℕ × ℕ :=
  if decide (b = 0) then qr else
    if decide (p * b ≤ qr.2) then (qr.1 + p, qr.2 - p * b) else qr

private lemma divModStep_zero (qr : ℕ × ℕ) (p : ℕ) : divModStep 0 qr p = qr := rfl

private lemma divModStep_pos {b : ℕ} (hb : b ≠ 0) (qr : ℕ × ℕ) (p : ℕ) :
    divModStep b qr p = if p * b ≤ qr.2 then (qr.1 + p, qr.2 - p * b) else qr := by
  simp [divModStep, hb]

private lemma foldl_divModStep_inv (a b : ℕ) (xs : List ℕ) (q r : ℕ)
    (hinv : b = 0 ∧ q = 0 ∧ r = a ∨ 0 < b ∧ q * b + r = a) :
    let res := xs.foldl (divModStep b) (q, r)
    b = 0 ∧ res.1 = 0 ∧ res.2 = a ∨ 0 < b ∧ res.1 * b + res.2 = a := by
  induction xs generalizing q r with
  | nil => exact hinv
  | cons p xs ih =>
    simp only [List.foldl_cons]
    rcases hinv with ⟨rfl, rfl, rfl⟩ | ⟨hb, heq⟩
    · rw [divModStep_zero]
      exact ih 0 r (Or.inl ⟨rfl, rfl, rfl⟩)
    · have hbnz : b ≠ 0 := Nat.ne_of_gt hb
      rw [divModStep_pos hbnz]
      by_cases hle : p * b ≤ r
      · rw [if_pos hle]
        exact ih (q + p) (r - p * b) (Or.inr ⟨hb, by rw [Nat.add_mul]; omega⟩)
      · rw [if_neg hle]
        exact ih q r (Or.inr ⟨hb, heq⟩)

private lemma foldl_divModStep_spec (a b : ℕ) (hb : 0 < b) (k q r : ℕ)
    (heq : q * b + r = a) (hrem : r < 2 ^ k * b) :
    (revPows k).foldl (divModStep b) (q, r) = (a / b, a % b) := by
  induction k generalizing q r with
  | zero =>
    simp only [revPows, List.foldl_nil, Nat.pow_zero, one_mul] at hrem ⊢
    have hdiv : q = a / b ∧ r = a % b := by
      have h1 : a / b = q := by
        rw [← heq, mul_comm q b, Nat.mul_add_div hb, Nat.div_eq_of_lt hrem, add_zero]
      have h2 : a % b = r := by
        rw [← heq, mul_comm q b, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
      exact ⟨h1.symm, h2.symm⟩
    exact Prod.ext hdiv.1 hdiv.2
  | succ k ih =>
    rw [revPows, List.foldl_cons]
    have hbnz : b ≠ 0 := Nat.ne_of_gt hb
    by_cases hle : 2 ^ k * b ≤ r
    · have hstep : divModStep b (q, r) (2 ^ k) = (q + 2 ^ k, r - 2 ^ k * b) := by
        simp [divModStep, hbnz, hle]
      rw [hstep]
      apply ih (q + 2 ^ k) (r - 2 ^ k * b)
      · rw [Nat.add_mul]; omega
      · have h2 : 2 ^ (k + 1) * b = 2 ^ k * b + 2 ^ k * b := by rw [Nat.pow_succ]; ring
        rw [h2] at hrem
        omega
    · have hstep : divModStep b (q, r) (2 ^ k) = (q, r) := by
        simp [divModStep, hbnz, hle]
      rw [hstep]
      exact ih q r heq (Nat.lt_of_not_ge hle)

theorem isPolyTime_divModNat : IsPolyTime (fun p : ℕ × ℕ => (p.1 / p.2, p.1 % p.2)) := by
  have hPb : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.2 * q.1.1.2) :=
    zz00
      (zz02 isPolyTime_snd
        (zz00 (zz00 isPolyTime_fst isPolyTime_fst) isPolyTime_snd))
      isPolyTime_mulNat
  have hNewQ : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.2.1 + q.2) :=
    zz00
      (zz02
        (zz00 (zz00 isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        isPolyTime_snd)
      isPolyTime_addNat
  have hNewR : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.2.2 - q.2 * q.1.1.2) :=
    zz00
      (zz02
        (zz00 (zz00 isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
        hPb)
      isPolyTime_subNat
  have hCondLe : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => decide (q.2 * q.1.1.2 ≤ q.1.2.2)) :=
    zz00
      (zz02 hPb
        (zz00 (zz00 isPolyTime_fst isPolyTime_snd) isPolyTime_snd))
      isPolyTime_leNat
  have hCondB0 : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => decide (q.1.1.2 = 0)) :=
    zz00
      (zz02
        (zz00 (zz00 isPolyTime_fst isPolyTime_fst) isPolyTime_snd)
        (isPolyTime_const 0))
      isPolyTime_eqNat
  have hQR : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.2) :=
    zz00 isPolyTime_fst isPolyTime_snd
  have hInner : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
      if decide (q.2 * q.1.1.2 ≤ q.1.2.2) then (q.1.2.1 + q.2, q.1.2.2 - q.2 * q.1.1.2) else q.1.2) :=
    isPolyTime_ite hCondLe (zz02 hNewQ hNewR) hQR
  have hStep : IsPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => divModStep q.1.1.2 q.1.2 q.2) :=
    isPolyTime_ite hCondB0 hQR hInner
  have hInit : IsPolyTime (fun ab : ℕ × ℕ => (0, ab.1)) :=
    zz02 (isPolyTime_const 0) isPolyTime_fst
  let B : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C 1
  have hFold : IsPolyTime (fun p : (ℕ × ℕ) × List ℕ => p.2.foldl (divModStep p.1.2) (0, p.1.1)) := by
    refine isPolyTime_foldlCtx hInit hStep B ?_
    intro ab done rem
    let N := (bitEncode (ab, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => divModStep ab.2 b g) (0, ab.1) =
        done.foldl (divModStep ab.2) (0, ab.1) := rfl
    rw [hfold_eq]
    have hinit_inv : ab.2 = 0 ∧ 0 = 0 ∧ ab.1 = ab.1 ∨ 0 < ab.2 ∧ 0 * ab.2 + ab.1 = ab.1 := by
      rcases Nat.eq_zero_or_pos ab.2 with h0 | hb
      · exact Or.inl ⟨h0, rfl, rfl⟩
      · exact Or.inr ⟨hb, by ring⟩
    have hinv := foldl_divModStep_inv ab.1 ab.2 done 0 ab.1 hinit_inv
    have hq_le : (done.foldl (divModStep ab.2) (0, ab.1)).1 ≤ ab.1 := by
      rcases hinv with ⟨_, hq, _⟩ | ⟨hb, heq⟩
      · omega
      · have h1 : (done.foldl (divModStep ab.2) (0, ab.1)).1 ≤
            (done.foldl (divModStep ab.2) (0, ab.1)).1 * ab.2 := Nat.le_mul_of_pos_right _ hb
        omega
    have hr_le : (done.foldl (divModStep ab.2) (0, ab.1)).2 ≤ ab.1 := by
      rcases hinv with ⟨_, _, hr⟩ | ⟨_, heq⟩ <;> omega
    have hlen_a : (encodeNat ab.1).length ≤ N := by
      have h1 : (encodeNat ab.1).length ≤ (bitEncode ab).length := by
        rw [bitEncode_pair, bitEncode_nat_eq, List.length_append, length_delimit]; omega
      have h2 : (bitEncode ab).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append, length_delimit]; omega
      omega
    have hq_len : (encodeNat (done.foldl (divModStep ab.2) (0, ab.1)).1).length ≤ N :=
      le_trans (encodeNat_length_mono hq_le) hlen_a
    have hr_len : (encodeNat (done.foldl (divModStep ab.2) (0, ab.1)).2).length ≤ N :=
      le_trans (encodeNat_length_mono hr_le) hlen_a
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq, bitEncode_nat_eq]
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hPows : IsPolyTime (fun ab : ℕ × ℕ => revPows (encodeNat ab.1).length) :=
    zz00 (f := Prod.fst) (g := fun n : ℕ => revPows (encodeNat n).length)
      isPolyTime_fst isPolyTime_powersDesc
  have hPrep : IsPolyTime (fun ab : ℕ × ℕ => (ab, revPows (encodeNat ab.1).length)) :=
    zz02 isPolyTime_id hPows
  have hComp := zz00 hPrep hFold
  have heq : (fun ab : ℕ × ℕ => (revPows (encodeNat ab.1).length).foldl (divModStep ab.2) (0, ab.1)) =
      (fun ab : ℕ × ℕ => (ab.1 / ab.2, ab.1 % ab.2)) := by
    funext ⟨a, b⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · have hinv := foldl_divModStep_inv a 0 (revPows (encodeNat a).length) 0 a (Or.inl ⟨rfl, rfl, rfl⟩)
      rcases hinv with ⟨_, h1, h2⟩ | ⟨hc, _⟩
      · simp [Prod.ext_iff, h1, h2]
      · omega
    · apply foldl_divModStep_spec a b hb _ 0 a (by ring)
      have hlt := ofBitsLE_lt_two_pow (encodeNat a)
      rw [ofBitsLE_encodeNat] at hlt
      exact lt_of_lt_of_le hlt (Nat.le_mul_of_pos_right _ hb)
  exact heq ▸ hComp

theorem isPolyTime_modNat : IsPolyTime (fun p : ℕ × ℕ => p.1 % p.2) :=
  zz00 isPolyTime_divModNat isPolyTime_snd

private lemma foldl_indices_spec {α : Type*} (xs : List α) (k : ℕ) (acc : List ℕ) :
    xs.foldl (fun (st : List ℕ × ℕ) (_ : α) => (st.1 ++ [st.2], st.2 + 1)) (acc, k) =
      (acc ++ (List.range xs.length).map (k + ·), k + xs.length) := by
  induction xs generalizing k acc with
  | nil => simp
  | cons _ xs ih =>
    simp only [List.foldl_cons, ih, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map, List.append_assoc, List.singleton_append, Function.comp_def, Nat.add_zero]
    refine Prod.ext ?_ (by omega)
    have hmap : List.map (fun x => k + 1 + x) (List.range xs.length) =
        List.map ((fun x => k + x) ∘ Nat.succ) (List.range xs.length) :=
      List.map_congr_left fun i _ => by simp [Nat.add_assoc, Nat.add_comm 1 i]
    rw [hmap]
    rfl

private lemma bitEncode_range_len (k N : ℕ) (hk : k ≤ N) :
    (bitEncode (List.range k)).length ≤ k * (2 * N + 1) := by
  induction k with
  | zero => simp [bitEncode_nil]
  | succ k ih =>
    rw [List.range_succ, bitEncode_append, List.length_append, bitEncode_singleton, length_delimit,
      Nat.succ_mul]
    have h1 := ih (by omega)
    have hlt : k < 2 ^ N := lt_trans hk (Nat.lt_two_pow_self (n := N))
    have hlen : (bitEncode k).length ≤ N := by
      rw [bitEncode_nat_eq]; exact encodeNat_length_le_of_lt_two_pow k N hlt
    nlinarith

theorem isPolyTime_listIndices {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun xs : List α => List.range xs.length) := by
  have hAcc : IsPolyTime (fun q : (Bool × (List ℕ × ℕ)) × α => q.1.2.1 ++ [q.1.2.2]) :=
    zz00
      (zz02
        (zz00 (zz00 isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (zz00
          (zz00 (zz00 isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
          isPolyTime_singleton))
      isPolyTime_append
  have hK : IsPolyTime (fun q : (Bool × (List ℕ × ℕ)) × α => q.1.2.2 + 1) :=
    zz00
      (f := fun q : (Bool × (List ℕ × ℕ)) × α => (q.1.2.2, (1 : ℕ)))
      (g := fun p : ℕ × ℕ => p.1 + p.2)
      (zz02
        (zz00 (zz00 isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
        (isPolyTime_const (1 : ℕ)))
      isPolyTime_addNat
  have hStep := zz02 hAcc hK
  let B : Polynomial ℕ := Polynomial.C 4 * Polynomial.X * Polynomial.X + Polynomial.C 3 * Polynomial.X + Polynomial.C 1
  have hFold : IsPolyTime (fun p : Bool × List α =>
      p.2.foldl (fun (st : List ℕ × ℕ) (_ : α) => (st.1 ++ [st.2], st.2 + 1)) (([] : List ℕ), (0 : ℕ))) := by
    refine isPolyTime_foldlCtx (isPolyTime_const (([] : List ℕ), (0 : ℕ))) hStep B ?_
    intro a done rem
    let N := (bitEncode (a, done ++ rem)).length
    have hfold_eq : done.foldl (fun b _ => (b.1 ++ [b.2], b.2 + 1)) (([] : List ℕ), (0 : ℕ)) =
        done.foldl (fun (st : List ℕ × ℕ) (_ : α) => (st.1 ++ [st.2], st.2 + 1)) (([] : List ℕ), (0 : ℕ)) := rfl
    rw [hfold_eq, foldl_indices_spec, List.nil_append, zero_add]
    have heq_map : (List.range done.length).map (0 + ·) = List.range done.length := by
      simp
    rw [heq_map]
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hrange := bitEncode_range_len done.length N hdone_len
    have hlen_k : (encodeNat done.length).length ≤ N := by
      have hlt : done.length < 2 ^ N := lt_of_le_of_lt hdone_len Nat.lt_two_pow_self
      exact encodeNat_length_le_of_lt_two_pow done.length N hlt
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq]
    have hmul : done.length * (2 * N + 1) ≤ N * (2 * N + 1) :=
      Nat.mul_le_mul_right _ hdone_len
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hPrep : IsPolyTime (fun xs : List α => (false, xs)) :=
    zz02 (isPolyTime_const false) isPolyTime_id
  have hComp := zz00 (zz00 hPrep hFold) isPolyTime_fst
  have heq : (fun xs : List α =>
      (xs.foldl (fun (st : List ℕ × ℕ) (_ : α) => (st.1 ++ [st.2], st.2 + 1))
        (([] : List ℕ), (0 : ℕ))).1) =
      (fun xs : List α => List.range xs.length) := by
    funext xs; rw [foldl_indices_spec]; simp
  exact heq ▸ hComp

private lemma foldl_getD_spec {α : Type*} (i : ℕ) (xs : List α) (k : ℕ) (cur : α) :
    (xs.foldl (fun (st : ℕ × α) (x : α) =>
      (st.1 + 1, if decide (st.1 = i) then x else st.2)) (k, cur)).2 =
      if k ≤ i ∧ i < k + xs.length then xs[i - k]?.getD cur else cur := by
  induction xs generalizing k cur with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    by_cases hki : k = i
    · subst hki
      simp only [decide_true, ↓reduceIte]
      have hnot : ¬ (k + 1 ≤ k ∧ k < k + 1 + xs.length) := by omega
      have hyes : k ≤ k ∧ k < k + (xs.length + 1) := by omega
      rw [if_neg hnot, if_pos hyes]
      simp
    · simp only [hki, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : k + 1 ≤ i ∧ i < k + 1 + xs.length
      · have hle' : k ≤ i ∧ i < k + (xs.length + 1) := by omega
        rw [if_pos hle, if_pos hle']
        have hsub : i - k = (i - (k + 1)) + 1 := by omega
        rw [hsub]
        rfl
      · have hnot' : ¬ (k ≤ i ∧ i < k + (xs.length + 1)) := by omega
        rw [if_neg hle, if_neg hnot']

private lemma foldl_getD_inv {α : Type*} (i : ℕ) (xs : List α) (k : ℕ) (cur : α) :
    let res := xs.foldl (fun (st : ℕ × α) (x : α) =>
      (st.1 + 1, if decide (st.1 = i) then x else st.2)) (k, cur)
    res.1 = k + xs.length ∧ (res.2 = cur ∨ res.2 ∈ xs) := by
  induction xs generalizing k cur with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (k + 1) (if decide (k = i) then x else cur)
    refine ⟨by omega, ?_⟩
    rcases h1.2 with heq | hmem
    · rw [heq]
      by_cases h : k = i
      · simp [h]
      · simp [h]
    · exact Or.inr (List.mem_cons_of_mem _ hmem)

theorem isPolyTime_listGetD {α : Type} [BitstringEncoding α] (d : α) :
    IsPolyTime (fun p : List α × ℕ => p.1[p.2]?.getD d) := by
  have hCond : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α => decide (q.1.2.1 = q.1.1)) :=
    zz00
      (zz02
        (zz00 (zz00 isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (zz00 isPolyTime_fst isPolyTime_fst))
      isPolyTime_eqNat
  have hK : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α => q.1.2.1 + 1) :=
    zz00
      (f := fun q : (ℕ × (ℕ × α)) × α => (q.1.2.1, (1 : ℕ)))
      (g := fun p : ℕ × ℕ => p.1 + p.2)
      (zz02
        (zz00 (zz00 isPolyTime_fst isPolyTime_snd) isPolyTime_fst)
        (isPolyTime_const (1 : ℕ)))
      isPolyTime_addNat
  have hCur : IsPolyTime (fun q : (ℕ × (ℕ × α)) × α =>
      if decide (q.1.2.1 = q.1.1) then q.2 else q.1.2.2) :=
    isPolyTime_ite hCond isPolyTime_snd
      (zz00 (zz00 isPolyTime_fst isPolyTime_snd) isPolyTime_snd)
  have hStep := zz02 hK hCur
  let D : ℕ := (bitEncode d).length
  let B : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C (D + 1)
  have hFold : IsPolyTime (fun p : ℕ × List α =>
      p.2.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = p.1) then x else st.2)) ((0 : ℕ), d)) := by
    refine isPolyTime_foldlCtx (isPolyTime_const ((0 : ℕ), d)) hStep B ?_
    intro i done rem
    let N := (bitEncode (i, done ++ rem)).length
    have hfold_eq : done.foldl (fun b g => (b.1 + 1, if decide (b.1 = i) then g else b.2)) ((0 : ℕ), d) =
        done.foldl (fun (st : ℕ × α) (x : α) =>
          (st.1 + 1, if decide (st.1 = i) then x else st.2)) ((0 : ℕ), d) := rfl
    rw [hfold_eq]
    obtain ⟨hk, hmem⟩ := foldl_getD_inv i done 0 d
    rw [zero_add] at hk
    have hdone_len : done.length ≤ N := by
      have h1 := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h1
      have h2 : (bitEncode (done ++ rem)).length ≤ N := by
        simp only [N, bitEncode_pair, List.length_append]; omega
      omega
    have hk_len : (encodeNat done.length).length ≤ N :=
      encodeNat_length_le_of_lt_two_pow done.length N (lt_of_le_of_lt hdone_len Nat.lt_two_pow_self)
    have hcur_len : (bitEncode (done.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = i) then x else st.2)) (0, d)).2).length ≤ D + N := by
      rcases hmem with heq | hmem
      · rw [heq]; omega
      · have h1 := elem_bitEncode_le_list_bitEncode (List.mem_append_left rem hmem)
        have h2 : (bitEncode (done ++ rem)).length ≤ N := by
          simp only [N, bitEncode_pair, List.length_append]; omega
        omega
    rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_nat_eq, hk]
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hPrep : IsPolyTime (fun p : List α × ℕ => (p.2, p.1)) :=
    zz02 isPolyTime_snd isPolyTime_fst
  have hComp := zz00 (zz00 hPrep hFold) isPolyTime_snd
  have heq : (fun p : List α × ℕ =>
      (p.1.foldl (fun (st : ℕ × α) (x : α) =>
        (st.1 + 1, if decide (st.1 = p.2) then x else st.2)) ((0 : ℕ), d)).2) =
      (fun p : List α × ℕ => p.1[p.2]?.getD d) := by
    funext ⟨xs, i⟩
    rw [foldl_getD_spec]
    by_cases hi : i < xs.length
    · simp [hi]
    · simp [hi]
  exact heq ▸ hComp

end PolyTimeRatLib

namespace RawBridge

open LocalBitstring LocalBitstring.BitstringEncoding LocalBitstring.ComplexityTheory
open Computability Turing StateTransition
open PolyTimeLib

lemma bitEncode_listBool_nil : bitEncode ([] : List Bool) = [] := rfl

lemma bitEncode_listBool_cons (b : Bool) (xs : List Bool) :
    bitEncode (b :: xs) = true :: b :: false :: bitEncode xs := rfl

lemma bitEncode_listBool_append (xs ys : List Bool) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [List.cons_append, bitEncode_listBool_cons, ih]

lemma bitEncode_listBool_len (xs : List Bool) :
    (bitEncode xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp only [bitEncode_listBool_cons, List.length_cons, ih]; omega

private abbrev wrapTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun _ o => o)
        (.branch Option.isSome
          (.push 1 (fun v => v.getD false)
            (.load (fun _ => none) (.goto fun _ => 0)))
          (.load (fun _ => none) (.goto fun _ => 1)))
    | 1 =>
      .pop 1 (fun _ o => o)
        (.branch Option.isSome
          (.push 0 (fun _ => false)
            (.push 0 (fun v => v.getD false)
              (.push 0 (fun _ => true)
                (.load (fun _ => none) (.goto fun _ => 1)))))
          (.load (fun _ => none) .halt))

private abbrev mkWrapCfg (l : Option (Fin 2)) (s0 s1 : List Bool) : wrapTM.Cfg :=
  ⟨l, none, fun i => if i = 0 then s0 else s1⟩

private lemma wrap_p0 (xs acc : List Bool) :
    (flip bind wrapTM.step)^[xs.length + 1] (some (mkWrapCfg (some 0) xs acc)) =
      some (mkWrapCfg (some 1) [] (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    change TM2.step wrapTM.m ⟨some 0, _, _⟩ = some ⟨some 1, _, _⟩
    simp [wrapTM, TM2.step, TM2.stepAux]
  | cons b xs ih =>
    have hstep : wrapTM.step (mkWrapCfg (some 0) (b :: xs) acc) =
        some (mkWrapCfg (some 0) xs (b :: acc)) := by
      change TM2.step wrapTM.m ⟨some 0, _, _⟩ = some ⟨some 0, _, _⟩
      simp [wrapTM, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind wrapTM.step)^[xs.length + 1] (wrapTM.step (mkWrapCfg (some 0) (b :: xs) acc)) = _
    rw [hstep, ih (b :: acc), List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma wrap_p1 (zs acc : List Bool) :
    (flip bind wrapTM.step)^[zs.length + 1] (some (mkWrapCfg (some 1) acc zs)) =
      some (mkWrapCfg none (bitEncode zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, List.reverse_nil, bitEncode_listBool_nil,
      List.nil_append]
    change TM2.step wrapTM.m ⟨some 1, _, _⟩ = some ⟨none, _, _⟩
    simp [wrapTM, TM2.step, TM2.stepAux]
  | cons b zs ih =>
    have hstep : wrapTM.step (mkWrapCfg (some 1) acc (b :: zs)) =
        some (mkWrapCfg (some 1) (true :: b :: false :: acc) zs) := by
      change TM2.step wrapTM.m ⟨some 1, _, _⟩ = some ⟨some 1, _, _⟩
      simp [wrapTM, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind wrapTM.step)^[zs.length + 1] (wrapTM.step (mkWrapCfg (some 1) acc (b :: zs))) = _
    rw [hstep, ih (true :: b :: false :: acc), List.reverse_cons, bitEncode_listBool_append,
      List.append_assoc]
    rfl

theorem wrapTM_poly :
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool)
      (bitEncode : List Bool → List Bool) id) := by
  refine ⟨{
    tm := wrapTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun xs => ?_
  }⟩
  change TM2OutputsInTime wrapTM (List.map (Equiv.refl Bool).invFun xs)
    (some (List.map (Equiv.refl Bool).invFun (bitEncode xs)))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval xs.length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList wrapTM xs = mkWrapCfg (some 0) xs [] := by
    dsimp [initList, mkWrapCfg, wrapTM]
  have hhalt : mkWrapCfg none (bitEncode xs) [] = haltList wrapTM (bitEncode xs) := by
    dsimp [haltList, mkWrapCfg, wrapTM]
  have hp0 := wrap_p0 xs []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := wrap_p1 xs.reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse, hhalt] at hp1
  let eAll := EvalsTo.trans wrapTM.step _ _ _ ⟨xs.length + 1, hp0⟩ ⟨xs.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

private abbrev unwrapTM : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 2
  main := 0
  σ := Option Bool × Option Bool
  initialState := (none, none)
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 =>
      .pop 0 (fun v o1 => (o1, v.2))
        (.pop 0 (fun v o2 => (v.1, o2))
          (.pop 0 (fun v _ => v)
            (.branch (fun v => v.1.isSome)
              (.push 1 (fun v => v.2.getD false)
                (.load (fun _ => (none, none)) (.goto fun _ => 0)))
              (.load (fun _ => (none, none)) (.goto fun _ => 1)))))
    | 1 =>
      .pop 1 (fun v o => (o, v.2))
        (.branch (fun v => v.1.isSome)
          (.push 0 (fun v => v.1.getD false)
            (.load (fun _ => (none, none)) (.goto fun _ => 1)))
          (.load (fun _ => (none, none)) .halt))

private abbrev mkUnwrapCfg (l : Option (Fin 2)) (s0 s1 : List Bool) : unwrapTM.Cfg :=
  ⟨l, (none, none), fun i => if i = 0 then s0 else s1⟩

private lemma unwrap_p0 (xs acc : List Bool) :
    (flip bind unwrapTM.step)^[xs.length + 1] (some (mkUnwrapCfg (some 0) (bitEncode xs) acc)) =
      some (mkUnwrapCfg (some 1) [] (xs.reverse ++ acc)) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, bitEncode_listBool_nil]
    change TM2.step unwrapTM.m ⟨some 0, _, _⟩ = some ⟨some 1, _, _⟩
    simp [unwrapTM, TM2.step, TM2.stepAux]
  | cons b xs ih =>
    have hstep : unwrapTM.step (mkUnwrapCfg (some 0) (bitEncode (b :: xs)) acc) =
        some (mkUnwrapCfg (some 0) (bitEncode xs) (b :: acc)) := by
      rw [bitEncode_listBool_cons]
      change TM2.step unwrapTM.m ⟨some 0, _, _⟩ = some ⟨some 0, _, _⟩
      simp [unwrapTM, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind unwrapTM.step)^[xs.length + 1]
      (unwrapTM.step (mkUnwrapCfg (some 0) (bitEncode (b :: xs)) acc)) = _
    rw [hstep, ih (b :: acc), List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma unwrap_p1 (zs acc : List Bool) :
    (flip bind unwrapTM.step)^[zs.length + 1] (some (mkUnwrapCfg (some 1) acc zs)) =
      some (mkUnwrapCfg none (zs.reverse ++ acc) []) := by
  induction zs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one, List.reverse_nil, List.nil_append]
    change TM2.step unwrapTM.m ⟨some 1, _, _⟩ = some ⟨none, _, _⟩
    simp [unwrapTM, TM2.step, TM2.stepAux]
  | cons b zs ih =>
    have hstep : unwrapTM.step (mkUnwrapCfg (some 1) acc (b :: zs)) =
        some (mkUnwrapCfg (some 1) (b :: acc) zs) := by
      change TM2.step unwrapTM.m ⟨some 1, _, _⟩ = some ⟨some 1, _, _⟩
      simp [unwrapTM, TM2.step, TM2.stepAux]
      funext i; fin_cases i <;> simp
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind unwrapTM.step)^[zs.length + 1]
      (unwrapTM.step (mkUnwrapCfg (some 1) acc (b :: zs))) = _
    rw [hstep, ih (b :: acc), List.reverse_cons, List.append_assoc, List.singleton_append]

theorem unwrapTM_poly :
    Nonempty (TM2ComputableInPolyTime (bitEncode : List Bool → List Bool)
      (id : List Bool → List Bool) id) := by
  refine ⟨{
    tm := unwrapTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
    outputsFun := fun xs => ?_
  }⟩
  change TM2OutputsInTime unwrapTM (List.map (Equiv.refl Bool).invFun (bitEncode xs))
    (some (List.map (Equiv.refl Bool).invFun xs))
    ((Polynomial.C 2 * Polynomial.X + Polynomial.C 2).eval (bitEncode xs).length)
  simp only [Equiv.refl, List.map_id]
  have hinit : initList unwrapTM (bitEncode xs) = mkUnwrapCfg (some 0) (bitEncode xs) [] := by
    dsimp [initList, mkUnwrapCfg, unwrapTM]
  have hhalt : mkUnwrapCfg none xs [] = haltList unwrapTM xs := by
    dsimp [haltList, mkUnwrapCfg, unwrapTM]
  have hp0 := unwrap_p0 xs []
  rw [List.append_nil, ← hinit] at hp0
  have hp1 := unwrap_p1 xs.reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse, hhalt] at hp1
  let eAll := EvalsTo.trans unwrapTM.step _ _ _ ⟨xs.length + 1, hp0⟩ ⟨xs.length + 1, hp1⟩
  refine ⟨eAll, ?_⟩
  dsimp only [eAll, EvalsTo.trans]
  have hlen := bitEncode_listBool_len xs
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

theorem raw_of_isPolyTime {f : List Bool → List Bool}
    (hf : IsPolyTime f) : Nonempty (TM2ComputableInPolyTime id id f) := by
  have h1 := tm2CompPoly wrapTM_poly hf
  have h2 := tm2CompPoly h1 unwrapTM_poly
  exact h2

end RawBridge

namespace H3Bits

open LocalBitstring LocalBitstring.BitstringEncoding LocalBitstring.ComplexityTheory
open Computability Turing StateTransition BigOperators Matrix
open PolyTimeLib PolyTimeRatLib RawBridge

lemma pt_fst {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β × γ} (hf : IsPolyTime f) : IsPolyTime (fun x => (f x).1) :=
  zz00 (β := β × γ) hf isPolyTime_fst

lemma pt_snd {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
    {f : α → β × γ} (hf : IsPolyTime f) : IsPolyTime (fun x => (f x).2) :=
  zz00 (β := β × γ) hf isPolyTime_snd

lemma pt_addNat {α : Type} [BitstringEncoding α] {a b : α → ℕ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => a x + b x) :=
  zz00 (β := ℕ × ℕ) (zz02 ha hb) isPolyTime_addNat

lemma pt_subNat {α : Type} [BitstringEncoding α] {a b : α → ℕ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => a x - b x) :=
  zz00 (β := ℕ × ℕ) (zz02 ha hb) isPolyTime_subNat

lemma pt_mulNat {α : Type} [BitstringEncoding α] {a b : α → ℕ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => a x * b x) :=
  zz00 (β := ℕ × ℕ) (zz02 ha hb) isPolyTime_mulNat

lemma pt_modNat {α : Type} [BitstringEncoding α] {a b : α → ℕ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => a x % b x) :=
  zz00 (β := ℕ × ℕ) (zz02 ha hb) isPolyTime_modNat

lemma pt_leNat {α : Type} [BitstringEncoding α] {a b : α → ℕ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => decide (a x ≤ b x)) :=
  zz00 (β := ℕ × ℕ) (zz02 ha hb) isPolyTime_leNat

lemma pt_eqNat {α : Type} [BitstringEncoding α] {a b : α → ℕ}
    (ha : IsPolyTime a) (hb : IsPolyTime b) : IsPolyTime (fun x => decide (a x = b x)) :=
  zz00 (β := ℕ × ℕ) (zz02 ha hb) isPolyTime_eqNat

lemma pt_getD {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (d : β)
    {f : α → List β} {i : α → ℕ} (hf : IsPolyTime f) (hi : IsPolyTime i) :
    IsPolyTime (fun x => (f x)[i x]?.getD d) :=
  zz00 (β := List β × ℕ) (zz02 hf hi) (isPolyTime_listGetD d)

theorem isPolyTime_polySqrt : IsPolyTime polySqrt := by
  let Q := List Bool × ℕ
  have hQ : IsPolyTime (fun q : Q => q) := isPolyTime_id
  have hLen : IsPolyTime (fun q : Q => q.1.length) :=
    zz00 (β := List Bool) (pt_fst hQ) isPolyTime_listLength
  have hK1 : IsPolyTime (fun q : Q => q.2 + 1) :=
    pt_addNat (pt_snd hQ) (isPolyTime_const (1 : ℕ))
  have hSq : IsPolyTime (fun q : Q => (q.2 + 1) * (q.2 + 1)) :=
    pt_mulNat hK1 hK1
  have hCond : IsPolyTime (fun q : Q => decide ((q.2 + 1) * (q.2 + 1) ≤ q.1.length)) :=
    pt_leNat hSq hLen
  have hBody : IsPolyTime (fun q : Q =>
      if decide ((q.2 + 1) * (q.2 + 1) ≤ q.1.length) then [true] else ([] : List Bool)) :=
    isPolyTime_ite hCond (isPolyTime_const [true]) (isPolyTime_const ([] : List Bool))
  have hList : IsPolyTime (fun inp : List Bool =>
      (List.range inp.length).flatMap fun k =>
        if decide ((k + 1) * (k + 1) ≤ inp.length) then [true] else ([] : List Bool)) :=
    isPolyTime_flatMapCtx isPolyTime_listIndices hBody
  exact zz00
    (f := fun inp : List Bool =>
      (List.range inp.length).flatMap fun k =>
        if decide ((k + 1) * (k + 1) ≤ inp.length) then [true] else ([] : List Bool))
    (g := List.length)
    hList (isPolyTime_listLength (α := Bool))

theorem isPolyTime_vertsUpTo : IsPolyTime (fun p : List Bool × ℕ => vertsUpTo p.1 p.2) := by
  let Q := (List Bool × ℕ) × ℕ
  have hQ : IsPolyTime (fun q : Q => q) := isPolyTime_id
  have hM := pt_snd (pt_fst hQ)
  have hK1 : IsPolyTime (fun q : Q => q.2 + 1) :=
    pt_addNat (pt_snd hQ) (isPolyTime_const (1 : ℕ))
  have hCond : IsPolyTime (fun q : Q => decide (q.2 + 1 ≤ q.1.2)) :=
    pt_leNat hK1 hM
  have hBody : IsPolyTime (fun q : Q => if decide (q.2 + 1 ≤ q.1.2) then [q.2] else ([] : List ℕ)) :=
    isPolyTime_ite hCond (zz00 (β := ℕ) (pt_snd hQ) isPolyTime_singleton)
      (isPolyTime_const ([] : List ℕ))
  have hRange : IsPolyTime (fun p : List Bool × ℕ => List.range p.1.length) :=
    zz00 (β := List Bool) (isPolyTime_fst (α := List Bool) (β := ℕ))
      isPolyTime_listIndices
  exact isPolyTime_flatMapCtx hRange hBody

end H3Bits
/- Private H3 feasibility test. Credit @GearoidDC. The proof uses the
   attributed PolyTimeLib and RawBridge in Poly.lean. -/
namespace H3Test
open H3Bits LocalBitstring LocalBitstring.BitstringEncoding LocalBitstring.ComplexityTheory
open PolyTimeLib PolyTimeRatLib RawBridge
variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

lemma ptAnd {a b : α → Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => a x && b x) :=
  zz00 (zz02 ha hb) isPolyTime_and

lemma ptOr {a b : α → Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => a x || b x) :=
  zz00 (zz02 ha hb) isPolyTime_or

lemma anyLen {γ : Type} (l : List γ) (p : γ → Bool) :
    decide (1 ≤ (l.flatMap fun i => if p i then [true] else []).length) = l.any p := by
  induction l with
  | nil => simp
  | cons i l ih =>
    cases h : p i
    · simpa [h] using ih
    · simp [h]

lemma ptAny {f : α → List β} {p : α × β → Bool}
    (hf : IsPolyTime f) (hp : IsPolyTime p) :
    IsPolyTime (fun x => (f x).any (fun b => p (x,b))) := by
  have g : IsPolyTime (fun z => if p z then [true] else ([] : Bits)) :=
    isPolyTime_ite hp (isPolyTime_const [true]) (isPolyTime_const ([] : Bits))
  have j := isPolyTime_flatMapCtx hf g
  have t := pt_leNat (isPolyTime_const 1) (zz00 j (isPolyTime_listLength (α:=Bool)))
  simp only [anyLen] at t
  exact t

theorem ptVertices : IsPolyTime vertices :=
  zz00 (β:=Bits × ℕ) (zz02 isPolyTime_id isPolyTime_polySqrt) isPolyTime_vertsUpTo

theorem ptPairs : IsPolyTime pairs := by
  have a : IsPolyTime (fun z : Bits × ℕ => vertices z.1) :=
    zz00 isPolyTime_fst ptVertices
  have b : IsPolyTime (fun z : (Bits × ℕ) × ℕ => (z.1.2,z.2)) :=
    zz02 (pt_snd isPolyTime_fst) isPolyTime_snd
  exact isPolyTime_flatMapCtx ptVertices (isPolyTime_mapCtx a b)

lemma ptEntry {x : α → Bits} {i j : α → ℕ} (hx : IsPolyTime x)
    (hi : IsPolyTime i) (hj : IsPolyTime j) :
    IsPolyTime (fun a => entry (x a) (i a) (j a)) :=
  pt_getD false hx (pt_addNat (pt_mulNat hi (zz00 hx isPolyTime_polySqrt)) hj)

lemma ptClash {x : α → Bits} {p q : α → Arc}
    (hx : IsPolyTime x) (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime (fun a => clash (x a) (p a) (q a)) :=
  ptOr (ptOr (ptOr (ptEntry hx (pt_fst hp) (pt_fst hq))
    (ptEntry hx (pt_fst hp) (pt_snd hq))) (ptEntry hx (pt_snd hp) (pt_fst hq)))
    (ptEntry hx (pt_snd hp) (pt_snd hq))

lemma ptSame {p q : α → Arc} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime (fun a => same (p a) (q a)) :=
  ptOr (ptAnd (pt_eqNat (pt_fst hp) (pt_fst hq)) (pt_eqNat (pt_snd hp) (pt_snd hq)))
    (ptAnd (pt_eqNat (pt_fst hp) (pt_snd hq)) (pt_eqNat (pt_snd hp) (pt_fst hq)))

theorem ptScan : IsPolyTime (fun q : (Bits × Chosen) × Arc => scan q.1.1 q.1.2 q.2) := by
  let Q := (Bits × Chosen) × Arc
  have h : IsPolyTime (fun q : Q => q) := isPolyTime_id
  have x := pt_fst (pt_fst h)
  have s := pt_snd (pt_fst h)
  have e := pt_snd h
  have hh : IsPolyTime (fun z : Q × Arc => z) := isPolyTime_id
  have cl : IsPolyTime (fun z : Q × Arc => clash z.1.1.1 z.1.2 z.2) :=
    ptClash (pt_fst (pt_fst (pt_fst hh))) (pt_snd (pt_fst hh)) (pt_snd hh)
  have test := ptAnd (ptEntry x (pt_fst e) (pt_snd e)) (zz00 (ptAny s cl) isPolyTime_not)
  have add : IsPolyTime (fun q : Q => [q.2] ++ q.1.2) :=
    zz00 (zz02 (zz00 e isPolyTime_singleton) s) isPolyTime_append
  exact isPolyTime_ite test add s

lemma scanSize (x : Bits) (l s : Chosen) :
    (bitEncode (l.foldl (scan x) s)).length ≤ (bitEncode l).length + (bitEncode s).length := by
  induction l generalizing s with
  | nil => simp [bitEncode_nil]
  | cons p l ih =>
    rw [List.foldl_cons,bitEncode_cons,List.length_append]
    apply (ih (scan x s p)).trans
    unfold scan
    split
    · rw [bitEncode_cons,List.length_append]; omega
    · omega

theorem ptChosen : IsPolyTime chosen := by
  have loop := isPolyTime_foldlCtx (init:=fun _ : Bits => ([] : Chosen))
    (step:=fun q : (Bits × Chosen) × Arc => scan q.1.1 q.1.2 q.2)
    (isPolyTime_const []) ptScan Polynomial.X (by
      intro x done rem
      rw [Polynomial.eval_X,bitEncode_pair,bitEncode_append,List.length_append,List.length_append]
      have h := scanSize x done []
      rw [bitEncode_nil,List.length_nil] at h
      exact h.trans (by omega))
  exact zz00 (β:=Bits × Chosen) (zz02 isPolyTime_id ptPairs) loop

theorem ptSolve : IsPolyTime solve := by
  have ch : IsPolyTime (fun z : Bits × Arc => chosen z.1) := zz00 isPolyTime_fst ptChosen
  have z : IsPolyTime (fun t : (Bits × Arc) × Arc => same t.1.2 t.2) :=
    ptSame (pt_snd isPolyTime_fst) isPolyTime_snd
  exact isPolyTime_mapCtx ptPairs (ptAny ch z)

theorem machine : Nonempty (Turing.TM2ComputableInPolyTime id id solve) :=
  raw_of_isPolyTime ptSolve

end H3Test

/- A polynomial clock for a deterministic local search.
   Credit @GearoidDC. The fold compiler and polynomial monotonicity
   proof come from the mo-38547 library attributed in Poly.lean. -/
namespace H3Test
open LocalBitstring LocalBitstring.BitstringEncoding LocalBitstring.ComplexityTheory
open PolyTimeLib PolyTimeRatLib RawBridge

lemma ticksPT (d : ℕ) : IsPolyTime (ticks d) := by
  induction d with
  | zero => exact isPolyTime_const [false]
  | succ d ih =>
    have more : IsPolyTime (fun x : Bits => [false] ++ x) :=
      zz00 (β:=Bits × Bits) (zz02 (isPolyTime_const [false]) isPolyTime_id) isPolyTime_append
    have body : IsPolyTime (fun q : Bits × Bool => ticks d q.1) :=
      zz00 isPolyTime_fst ih
    exact isPolyTime_flatMapCtx more body

end H3Test
namespace IMCounter
open Finset
variable {ι α : Type} (S : Finset ι) (a b : ι → α → ℕ)

lemma pickedCost {d : ι → ℕ} {l : List α} {c : α} (e : pick S a b d l = some c) :
    c ∈ l ∧ score S a d c ≤ score S b d c := by
  induction l with
  | nil => simp [pick] at e
  | cons h t ih =>
    rw [pick] at e
    split at e
    · cases e
      exact ⟨List.mem_cons_self,by assumption⟩
    · exact ⟨List.mem_cons_of_mem _ (ih e).1,(ih e).2⟩

end IMCounter
/- GearoidDC / Codex, private H3. Uses the parallel im-h3-1812 Poly extract
   of mo-38547 (Apache-2.0), credit @Aryan-Poonacha, @mattdorman and the
   PolyTimeLib contributors. The graph application is separate. -/
namespace IMCounter
open H3Bits LocalBitstring LocalBitstring.BitstringEncoding LocalBitstring.ComplexityTheory
open PolyTimeLib PolyTimeRatLib RawBridge

variable {X Y ι α : Type} [BitstringEncoding X] [BitstringEncoding Y]
  [BitstringEncoding ι] [BitstringEncoding α]

lemma elemSize (l : List α) (e : α) (h : e ∈ l) :
    (delimit (bitEncode e)).length ≤ (bitEncode l).length := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    rw [bitEncode_cons,List.length_append]
    rcases List.mem_cons.mp h with rfl|g
    · omega
    · exact (ih g).trans (Nat.le_add_left ..)

variable (S : X → Finset ι) (a b : X → ι → α → ℕ)

omit [BitstringEncoding X] [BitstringEncoding ι] in
lemma foldSize (x : X) (cs : List α) (l : List α) (ticks : List Bool) :
    (bitEncode (ticks.foldl (fun u _ => extend (S x) (a x) (b x) cs u) l)).length ≤
      (bitEncode l).length + ticks.length * (bitEncode cs).length := by
  induction ticks generalizing l with
  | nil => simp
  | cons h t ih =>
    rw [List.foldl_cons,List.length_cons,Nat.succ_mul]
    apply (ih _).trans
    unfold extend
    cases g : pick (S x) (a x) (b x) (debt (a x) (b x) l) cs with
    | none => simp only; omega
    | some c =>
      have sz := elemSize cs c (pickedCost _ _ _ g).1
      simp only [bitEncode_cons,List.length_append]
      omega

omit [BitstringEncoding ι] in
theorem polyLoop {menu : X → List α} {fuel : X → List Bool}
    (hm : IsPolyTime menu) (hf : IsPolyTime fuel)
    (hs : IsPolyTime (fun q : ((X × List α) × List α) × Bool =>
       extend (S q.1.1.1) (a q.1.1.1) (b q.1.1.1) q.1.1.2 q.1.2)) :
    IsPolyTime (fun x => history (S x) (a x) (b x) (menu x) (fuel x)) := by
  let Q := X × List α
  have loop := isPolyTime_foldlCtx (init:=fun _ : Q => ([] : List α))
    (step:=fun q : (Q × List α) × Bool =>
      extend (S q.1.1.1) (a q.1.1.1) (b q.1.1.1) q.1.1.2 q.1.2)
    (isPolyTime_const []) hs (Polynomial.X * Polynomial.X) (by
      intro q done rem
      have g := foldSize S a b q.1 q.2 [] done
      rw [bitEncode_nil,List.length_nil,zero_add] at g
      apply g.trans
      rw [Polynomial.eval_mul,Polynomial.eval_X,bitEncode_pair, List.length_append,
        length_delimit,bitEncode_pair,List.length_append]
      have h := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h
      exact Nat.mul_le_mul (by omega) (by omega))
  exact zz00 (β:=Q × List Bool) (zz02 (zz02 isPolyTime_id hm) hf) loop

variable [DecidableEq ι]

lemma transferPT {f g : X → Y} (hg : IsPolyTime g) (eq : ∀ t, f t = g t) : IsPolyTime f := by
  rw [funext eq]
  exact hg

omit [BitstringEncoding ι] [BitstringEncoding α] in
lemma scoreList (l : List ι) (h : l.Nodup) (f : ι → α → ℕ) (d : ι → ℕ) (c : α) :
    score l.toFinset f d c = (l.map (fun i => d i * f i c)).sum := by
  unfold score
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨nm,nd⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using nm),List.map_cons,
      List.sum_cons,ih nd]

omit [DecidableEq ι] in
lemma ptTotal {x : Y → X} {i : Y → ι} {l : Y → List α}
    (ha : IsPolyTime (fun p : (X × ι) × α => a p.1.1 p.1.2 p.2))
    (hx : IsPolyTime x) (hi : IsPolyTime i) (hl : IsPolyTime l) :
    IsPolyTime (fun y => total (a (x y)) (l y) (i y)) := by
  have step : IsPolyTime (fun p : Y × α => a (x p.1) (i p.1) p.2) :=
    zz00 (β:=(X × ι) × α) (zz02 (zz00 isPolyTime_fst (zz02 hx hi)) isPolyTime_snd) ha
  exact zz00 (β:=List ℕ) (isPolyTime_mapCtx hl step) isPolyTime_listSum

lemma ptScore {x : Y → X} {c : Y → α} {l : Y → List α}
    (rows : X → List ι) (hr : IsPolyTime rows) (nd : ∀ v, (rows v).Nodup)
    (ha : IsPolyTime (fun p : (X × ι) × α => a p.1.1 p.1.2 p.2))
    (hb : IsPolyTime (fun p : (X × ι) × α => b p.1.1 p.1.2 p.2))
    (f : X → ι → α → ℕ) (hf : IsPolyTime (fun p : (X × ι) × α => f p.1.1 p.1.2 p.2))
    (hx : IsPolyTime x) (hc : IsPolyTime c) (hl : IsPolyTime l) :
    IsPolyTime (fun y => score (rows (x y)).toFinset (f (x y))
      (debt (a (x y)) (b (x y)) (l y)) (c y)) := by
  have xx : IsPolyTime (fun p : Y × ι => x p.1) := zz00 isPolyTime_fst hx
  have ll : IsPolyTime (fun p : Y × ι => l p.1) := zz00 isPolyTime_fst hl
  have cc : IsPolyTime (fun p : Y × ι => c p.1) := zz00 isPolyTime_fst hc
  have val := pt_subNat (ptTotal a ha xx isPolyTime_snd ll) (ptTotal b hb xx isPolyTime_snd ll)
  have wt : IsPolyTime (fun p : Y × ι => f (x p.1) p.2 (c p.1)) :=
    zz00 (β:=(X × ι) × α) (zz02 (zz02 xx isPolyTime_snd) cc) hf
  have hs := zz00 (β:=List ℕ) (isPolyTime_mapCtx (zz00 hx hr) (pt_mulNat val wt)) isPolyTime_listSum
  refine transferPT hs ?_
  intro y
  exact scoreList (rows (x y)) (nd _) _ _ _

omit [DecidableEq ι] [BitstringEncoding ι] [BitstringEncoding α] in
lemma pickList (R : Finset ι) (u v : ι → α → ℕ) (d : ι → ℕ) (cs : List α) (z : α) (l : List α) :
    let L := cs.flatMap fun c => if decide (score R u d c ≤ score R v d c) then [c] else []
    (match pick R u v d cs with | none => l | some c => c :: l) =
      if decide (1 ≤ L.length) then [L[0]?.getD z] ++ l else l := by
  induction cs with
  | nil => simp [pick]
  | cons c cs ih =>
    by_cases h : score R u d c ≤ score R v d c
    · simp [pick,h]
    · simpa only [pick,h,if_false,decide_false, Bool.false_eq_true,List.flatMap_cons,
        List.nil_append] using ih

theorem polyHistory (z : α) (rows : X → List ι) (hr : IsPolyTime rows)
    (nd : ∀ v, (rows v).Nodup)
    (ha : IsPolyTime (fun p : (X × ι) × α => a p.1.1 p.1.2 p.2))
    (hb : IsPolyTime (fun p : (X × ι) × α => b p.1.1 p.1.2 p.2))
    {menu : X → List α} {fuel : X → List Bool} (hm : IsPolyTime menu) (hf : IsPolyTime fuel) :
    IsPolyTime (fun x => history (rows x).toFinset (a x) (b x) (menu x) (fuel x)) := by
  apply polyLoop _ a b hm hf
  let Q := ((X × List α) × List α) × Bool
  have j : IsPolyTime (fun p : Q => p) := isPolyTime_id
  -- Include the menu in the fold context for the length bound.
  have m := pt_snd (pt_fst (pt_fst j))
  have l := pt_snd (pt_fst j)
  have k : IsPolyTime (fun p : Q × α => p) := isPolyTime_id
  have xx := pt_fst (pt_fst (pt_fst (pt_fst k)))
  have ll := pt_snd (pt_fst (pt_fst k))
  have cc := pt_snd k
  have cmp := pt_leNat (ptScore a b rows hr nd ha hb a ha xx cc ll)
    (ptScore a b rows hr nd ha hb b hb xx cc ll)
  have ls := isPolyTime_flatMapCtx m
    (isPolyTime_ite cmp (zz00 cc isPolyTime_singleton) (isPolyTime_const ([] : List α)))
  have test := pt_leNat (isPolyTime_const 1) (zz00 ls (isPolyTime_listLength (α:=α)))
  have hd := pt_getD z ls (isPolyTime_const 0)
  have add := zz00 (zz02 (zz00 hd isPolyTime_singleton) l) isPolyTime_append
  have ans := isPolyTime_ite test add l
  refine transferPT ans ?_
  intro q
  exact pickList (rows q.1.1.1).toFinset (a q.1.1.1) (b q.1.1.1)
    (debt (a q.1.1.1) (b q.1.1.1) q.1.2) q.1.1.2 z q.1.2

/-- The same history as in historyCertificate. A graph application still
    has to prove its table, clock and subsequent processing hypotheses. -/
theorem rawHistory (z : α) (rows : List Bool → List ι)
    (u v : List Bool → ι → α → ℕ)
    (hr : IsPolyTime rows) (nd : ∀ x, (rows x).Nodup)
    (hu : IsPolyTime (fun p : (List Bool × ι) × α => u p.1.1 p.1.2 p.2))
    (hv : IsPolyTime (fun p : (List Bool × ι) × α => v p.1.1 p.1.2 p.2))
    {menu : List Bool → List α} {fuel : List Bool → List Bool}
    (hm : IsPolyTime menu) (hf : IsPolyTime fuel)
    {out : List Bool × List α → List Bool} (ho : IsPolyTime out) :
    Nonempty (Turing.TM2ComputableInPolyTime id id (fun x =>
      out (x, history (rows x).toFinset (u x) (v x) (menu x) (fuel x)))) := by
  apply raw_of_isPolyTime
  exact zz00 (β:=List Bool × List α)
    (zz02 isPolyTime_id (polyHistory u v z rows hr nd hu hv hm hf)) ho

end IMCounter

/- GearoidDC / Codex. H3 incident-block stage. The graph codec and list
   combinators come from the parallel H3Test pilot (PolyTimeLib credits
   in Poly.lean). This file imports no theorem of H2. -/
namespace Extract
open H3Test H3Bits IMCounter LocalBitstring LocalBitstring.BitstringEncoding
open LocalBitstring.ComplexityTheory PolyTimeLib PolyTimeRatLib RawBridge
open OMA.S_arxiv_1812_05930 Finset
variable {X Y : Type}
lemma filterFlatCost (l : List Y) (p : Y → Bool) :
    l.filter p = l.flatMap (fun i => if p i then [i] else []) := by
  induction l with
  | nil => rfl
  | cons a t ih => cases h : p a <;> simp [h,ih]

section
variable [BitstringEncoding X] [BitstringEncoding Y]
lemma ptFilter {l : X → List Y} {p : X × Y → Bool} (hl : IsPolyTime l) (hp : IsPolyTime p) :
    IsPolyTime (fun x => (l x).filter fun c => p (x,c)) := by
  have g : IsPolyTime (fun z : X × Y => if p z then [z.2] else []) :=
    isPolyTime_ite hp (zz00 isPolyTime_snd isPolyTime_singleton) (isPolyTime_const [])
  exact transferPT (isPolyTime_flatMapCtx hl g) (fun _ => filterFlatCost ..)

lemma ptTop (d : Y) {l : X → List Y} {w : X × Y → ℕ}
    (hl : IsPolyTime l) (hw : IsPolyTime w) :
    IsPolyTime (fun x => top d (l x) (fun c => w (x,c))) := by
  have h : IsPolyTime (fun t : (X × Y) × Y => t) := isPolyTime_id
  have q := pt_leNat (pt_addNat (zz00 (pt_fst h) hw) (isPolyTime_const 1))
    (zz00 (zz02 (pt_fst (pt_fst h)) (pt_snd h)) hw)
  have f := ptFilter hl (zz00 (ptAny (zz00 isPolyTime_fst hl) q) isPolyTime_not)
  exact pt_getD d f (isPolyTime_const 0)
end

lemma nodupVCost (x : Bits) : (vertices x).Nodup := by
  have h (l : List ℕ) (m : ℕ) : (l.flatMap fun i => if decide (i+1 ≤ m) then [i] else []) =
      l.filter fun i => decide (i+1 ≤ m) := (filterFlatCost ..).symm
  unfold vertices vertsUpTo
  rw [h]
  exact List.nodup_range.filter _

lemma nodupMenuCost (x : Bits) : (menu x).Nodup :=
  List.Nodup.filter _ ((nodupVCost x).product (nodupVCost x))

theorem ptMenu : IsPolyTime menu := by
  have t : IsPolyTime (fun p : Bits × Arc => entry p.1 p.2.1 p.2.2) :=
    ptEntry isPolyTime_fst (pt_fst isPolyTime_snd) (pt_snd isPolyTime_snd)
  exact ptFilter ptPairs t

lemma ptTouch [BitstringEncoding X] {u v : X → Arc} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime (fun x => touch (u x) (v x)) :=
  ptOr (ptOr (pt_eqNat (pt_fst hu) (pt_fst hv)) (pt_eqNat (pt_fst hu) (pt_snd hv)))
    (ptOr (pt_eqNat (pt_snd hu) (pt_fst hv)) (pt_eqNat (pt_snd hu) (pt_snd hv)))

theorem ptTrial : IsPolyTime (fun p : Bits × ℕ => trial p.1 p.2) := by
  let Q := Bits × ℕ
  have h : IsPolyTime (fun z : (Q × Arc) × Arc => z) := isPolyTime_id
  have g : IsPolyTime (fun z : (Q × Arc) × Arc => block z.1.1.2 z.1.2 z.2) :=
    isPolyTime_ite (ptTouch (pt_snd (pt_fst h)) (pt_snd h))
      (pt_snd (pt_fst (pt_fst h))) (isPolyTime_const 0)
  exact polyHistory (fun p : Q => block p.2) (fun _ => unitRow) (0,0)
    (fun p => menu p.1) (zz00 isPolyTime_fst ptMenu) (fun _ => nodupMenuCost _) g
    (isPolyTime_const 1) (zz00 isPolyTime_fst ptMenu) (zz00 isPolyTime_fst (ticksPT 5))

theorem ptQuota : IsPolyTime quota := by
  have m : IsPolyTime choices := isPolyTime_mapCtx isPolyTime_listIndices
    (pt_addNat isPolyTime_snd (isPolyTime_const 1))
  have ok : IsPolyTime (fun p : Bits × ℕ => goodQ p.1 p.2) :=
    pt_eqNat (zz00 ptTrial isPolyTime_listLength)
      (zz00 (zz00 isPolyTime_fst (ticksPT 5)) isPolyTime_listLength)
  exact ptTop 0 (ptFilter m ok) isPolyTime_snd

theorem ptSample : IsPolyTime sample :=
  zz00 (β:=Bits × ℕ) (zz02 isPolyTime_id ptQuota) ptTrial

theorem ptMatrix : IsPolyTime (fun p : Bits × Chosen => matrix p.1 p.2) := by
  have ch : IsPolyTime (fun z : (Bits × Chosen) × Arc => z.1.2) := pt_snd isPolyTime_fst
  have z : IsPolyTime (fun t : ((Bits × Chosen) × Arc) × Arc => same t.1.2 t.2) :=
    ptSame (pt_snd isPolyTime_fst) isPolyTime_snd
  exact isPolyTime_mapCtx (zz00 isPolyTime_fst ptPairs) (ptAny ch z)

theorem sampleMachine : Nonempty (Turing.TM2ComputableInPolyTime id id
    (fun x => matrix x (sample x))) := by
  have g := ptQuota
  have h : IsPolyTime (fun p : (Bits × Arc) × Arc => p) := isPolyTime_id
  exact rawHistory (0,0) menu (fun x => block (quota x)) (fun _ => unitRow)
    ptMenu nodupMenuCost (isPolyTime_ite (ptTouch (pt_snd (pt_fst h)) (pt_snd h))
      (zz00 (pt_fst (pt_fst h)) g) (isPolyTime_const 0)) (isPolyTime_const 1)
    ptMenu (ticksPT 5) ptMatrix

end Extract

/- GearoidDC / Codex. Validate and saturate candidate lists. The construction
   preserves each induced candidate and is safe even on arbitrary lists. -/
namespace Extract
open H3Test H3Bits IMCounter LocalBitstring LocalBitstring.BitstringEncoding
open LocalBitstring.ComplexityTheory PolyTimeLib PolyTimeRatLib RawBridge
open OMA.S_arxiv_1812_05930 Finset
variable {n : ℕ} {G : SimpleGraph (Fin n)} {M N : Finset (Sym2 (Fin n))}
  {s t : Chosen} {i j : Fin n}

theorem greedyPT : IsPolyTime (fun p : Bits × Chosen => greedy p.1 p.2) := by
  exact isPolyTime_foldlCtx (init:=fun _ : Bits => ([] : Chosen))
    (step:=fun q : (Bits × Chosen) × Arc => scan q.1.1 q.1.2 q.2)
    (isPolyTime_const []) ptScan Polynomial.X (by
      intro x done rem
      rw [Polynomial.eval_X,bitEncode_pair,bitEncode_append,List.length_append,List.length_append]
      have h := H3Test.scanSize x done []
      rw [bitEncode_nil,List.length_nil] at h
      exact h.trans (by omega))

theorem ptFinish : IsPolyTime (fun p : Bits × Chosen => finish p.1 p.2) := by
  have t : IsPolyTime (fun p : Bits × Chosen => p) := isPolyTime_id
  have s : IsPolyTime (fun p : ((Bits × Chosen) × Arc) × Arc => p) := isPolyTime_id
  have ps := zz00 (pt_fst t) ptPairs
  have ok := ptAny (pt_snd isPolyTime_fst) (ptSame (pt_snd (pt_fst s)) (pt_snd s))
  have a := zz00 (zz02 (ptFilter ps ok) ps) isPolyTime_append
  exact zz00 (β:=Bits × Chosen) (zz02 (pt_fst t) a) greedyPT

theorem ptEmitPool : IsPolyTime (fun p : Bits × List Chosen => emitPool p.1 p.2) := by
  have t : IsPolyTime (fun p : Bits × List Chosen => p) := isPolyTime_id
  have j : IsPolyTime (fun p : (Bits × List Chosen) × Chosen => p) := isPolyTime_id
  have a := isPolyTime_mapCtx (zz00 (zz02 (isPolyTime_const [([] : Chosen)]) (pt_snd t))
    isPolyTime_append) (zz00 (zz02 (pt_fst (pt_fst j)) (pt_snd j)) ptFinish)
  have pick := ptTop [] a (zz00 isPolyTime_snd (isPolyTime_listLength (α:=Arc)))
  exact zz00 (β:=Bits × Chosen) (zz02 (pt_fst t) pick) ptMatrix

end Extract
/- GearoidDC / Codex. Lift the actual sampled action list to the registered LP. -/
namespace Extract
open H3Test H3Bits IMCounter LocalBitstring LocalBitstring.BitstringEncoding
open LocalBitstring.ComplexityTheory PolyTimeLib PolyTimeRatLib RawBridge
open OMA.S_arxiv_1812_05930 Finset
theorem ptMass : IsPolyTime (fun z : Bits × Arc => mass z.1 z.2) := by
  have h : IsPolyTime (fun p : (Bits × Arc) × Arc => p) := isPolyTime_id
  have v := isPolyTime_ite (ptSame (pt_snd (pt_fst h)) (pt_snd h))
    (zz00 (pt_fst (pt_fst h)) ptQuota) (isPolyTime_const 0)
  exact zz00 (β:=List ℕ) (isPolyTime_mapCtx (zz00 isPolyTime_fst ptSample) v) isPolyTime_listSum

end Extract
/- Integer tests for the five vertex-price rows. Row indices are list
   positions so duplicate atoms remain distinct. GearoidDC / Codex. -/
namespace Extract
open H3Test H3Bits IMCounter LocalBitstring LocalBitstring.BitstringEncoding
open LocalBitstring.ComplexityTheory PolyTimeLib PolyTimeRatLib RawBridge
open OMA.S_arxiv_1812_05930 Finset
theorem ptIndices : IsPolyTime indices := zz00 (β:=List Row) isPolyTime_snd isPolyTime_listIndices
theorem ptAtom : IsPolyTime (fun p : Request × ℕ => atom p.1 p.2) :=
  pt_getD (show Row from (((0,0),(0,0)),(0,0,0))) (pt_snd isPolyTime_fst) isPolyTime_snd

theorem ptTarget : IsPolyTime (fun p : (Request × ℕ) × ℕ => target p.1.1 p.1.2 p.2) :=
  pt_fst (pt_snd (zz00 isPolyTime_fst ptAtom))

theorem ptOffer : IsPolyTime (fun p : (Request × ℕ) × ℕ => offer p.1.1 p.1.2 p.2) := by
  have h : IsPolyTime (fun p : (Request × ℕ) × ℕ => p) := isPolyTime_id
  have a := pt_fst (zz00 (pt_fst h) ptAtom)
  have v := pt_snd h
  have scale := pt_snd (pt_fst (pt_fst (pt_fst h)))
  exact pt_mulNat scale (pt_addNat
    (isPolyTime_ite (pt_eqNat (pt_fst (pt_fst a)) v) (pt_fst (pt_snd a)) (isPolyTime_const 0))
    (isPolyTime_ite (pt_eqNat (pt_snd (pt_fst a)) v) (pt_snd (pt_snd a)) (isPolyTime_const 0)))

theorem ptTime : IsPolyTime timeList := by rw [funext timeEq]; exact zz00 (β:=Bits) (pt_fst isPolyTime_fst) (ticksPT 30)

theorem ptBids : IsPolyTime bids :=
  polyHistory target offer 0 indices ptIndices (fun _ => List.nodup_range)
    ptTarget ptOffer (zz00 (pt_fst isPolyTime_fst) ptVertices) ptTime

theorem ptRejects : IsPolyTime rejects :=
  pt_leNat (pt_addNat (zz00 ptBids isPolyTime_listLength) (isPolyTime_const 1))
    (zz00 ptTime isPolyTime_listLength)

theorem ptDebts : IsPolyTime (fun p : Request × ℕ => debts p.1 p.2) :=
  pt_subNat (ptTotal target ptTarget isPolyTime_fst isPolyTime_snd (zz00 isPolyTime_fst ptBids))
    (ptTotal offer ptOffer isPolyTime_fst isPolyTime_snd (zz00 isPolyTime_fst ptBids))

theorem ptNum : IsPolyTime (fun p : Request × ℕ => num p.1 p.2) := by
  have h : IsPolyTime (fun p : Request × ℕ => p) := isPolyTime_id
  have u := pt_fst (pt_fst h)
  have g : IsPolyTime (fun p : (Request × ℕ) × ℕ => if decide (p.1.2 = p.2) then 1 else (0:ℕ)) :=
    isPolyTime_ite (pt_eqNat (pt_snd isPolyTime_fst) isPolyTime_snd)
      (isPolyTime_const 1) (isPolyTime_const 0)
  have f := zz00 (isPolyTime_mapCtx (zz00 (pt_fst h) ptBids) g) isPolyTime_listSum
  exact pt_addNat (pt_mulNat (pt_mulNat
    (pt_addNat (zz00 (pt_fst u) isPolyTime_listLength) (isPolyTime_const 1)) (pt_snd u)) f)
    (zz00 (zz00 (pt_fst h) ptTime) isPolyTime_listLength)

theorem ptFirst : IsPolyTime firstReject :=
  pt_getD (show Request from (([],0),[])) (ptFilter (isPolyTime_id (α:=List Request)) (zz00 (β:=Request) isPolyTime_snd ptRejects))
    (isPolyTime_const 0)

end Extract
/- The local search is a polynomial fold, including on malformed inputs.
   GearoidDC / Codex, with the PolyTimeLib and H3Test infrastructure. -/
namespace Extract
open H3Test H3Bits IMCounter LocalBitstring LocalBitstring.BitstringEncoding
open LocalBitstring.ComplexityTheory PolyTimeLib PolyTimeRatLib RawBridge
open OMA.S_arxiv_1812_05930 Finset
variable {X Y : Type} [BitstringEncoding X] [BitstringEncoding Y]
lemma ptCons {a : X → Y} {l : X → List Y} (ha : IsPolyTime a) (hl : IsPolyTime l) :
    IsPolyTime (fun x => a x :: l x) :=
  zz00 (β:=List Y × List Y) (zz02 (zz00 ha isPolyTime_singleton) hl) isPolyTime_append

lemma ptAvail {x : X → Bits} {U l : X → Chosen} (hx : IsPolyTime x)
    (hu : IsPolyTime U) (hl : IsPolyTime l) :
    IsPolyTime (fun q => avail (x q) (U q) (l q)) := by
  have t : IsPolyTime (fun z : (X × Arc) × Arc => z) := isPolyTime_id
  have cl := ptClash (zz00 (pt_fst (pt_fst t)) hx) (pt_snd (pt_fst t)) (pt_snd t)
  exact ptFilter hu (zz00 (ptAny (zz00 isPolyTime_fst hl) cl) isPolyTime_not)

lemma ptAdds {x : X → Bits} {U l : X → Chosen} (hx : IsPolyTime x)
    (hu : IsPolyTime U) (hl : IsPolyTime l) :
    IsPolyTime (fun q => adds (x q) (U q) (l q)) := by
  have k : IsPolyTime (fun t : X × Arc => t.2 :: l t.1) :=
    ptCons isPolyTime_snd (zz00 isPolyTime_fst hl)
  exact isPolyTime_mapCtx (ptAvail hx hu hl) k

lemma ptDrop {l : X → Chosen} {e : X → Arc} (hl : IsPolyTime l) (he : IsPolyTime e) :
    IsPolyTime (fun q => dropEdge (l q) (e q)) := by
  have b : IsPolyTime (fun t : X × Arc => same (e t.1) t.2) :=
    ptSame (zz00 isPolyTime_fst he) isPolyTime_snd
  exact ptFilter hl (zz00 b isPolyTime_not)

lemma ptReplace {x : X → Bits} {U l : X → Chosen} {e : X → Arc}
    {c : X × Arc → ℕ} (hx : IsPolyTime x) (hu : IsPolyTime U)
    (hl : IsPolyTime l) (he : IsPolyTime e) (hc : IsPolyTime c) :
    IsPolyTime (fun q => replaceAt (x q) (U q) (l q) (fun f => c (q,f)) (e q)) := by
  have hs := ptDrop hl he
  have j : IsPolyTime (fun p : X × Arc => p) := isPolyTime_id
  have h := ptCons (pt_snd j) (zz00 (pt_fst j) hs)
  have f := ptAdds (zz00 (pt_fst j) hx) (zz00 (pt_fst j) hu) h
  have g := pt_leNat (pt_addNat hc (isPolyTime_const 1))
    (zz00 (zz02 (pt_fst j) (zz00 (pt_fst j) he)) hc)
  have a := isPolyTime_ite g (zz00 h isPolyTime_singleton) (isPolyTime_const [])
  exact isPolyTime_flatMapCtx (ptAvail hx hu hs)
    (zz00 (zz02 f a) isPolyTime_append)

lemma ptMove {x : X → Bits} {U l : X → Chosen} {c : X × Arc → ℕ}
    (hx : IsPolyTime x) (hu : IsPolyTime U) (hl : IsPolyTime l) (hc : IsPolyTime c) :
    IsPolyTime (fun q => move (x q) (U q) (fun f => c (q,f)) (l q)) := by
  have j : IsPolyTime (fun p : X × Arc => p) := isPolyTime_id
  have k : IsPolyTime (fun p : (X × Arc) × Arc => p) := isPolyTime_id
  have step := ptReplace (zz00 (pt_fst j) hx) (zz00 (pt_fst j) hu)
    (zz00 (pt_fst j) hl) (pt_snd j)
    (zz00 (zz02 (pt_fst (pt_fst k)) (pt_snd k)) hc)
  have ls := zz00 (zz02 (ptAdds hx hu hl) (isPolyTime_flatMapCtx hl step)) isPolyTime_append
  have cmp := pt_leNat (isPolyTime_const 1) (zz00 ls isPolyTime_listLength)
  have tr := isPolyTime_ite cmp (pt_getD [] ls (isPolyTime_const 0)) hl
  refine transferPT tr ?_
  intro q
  change move (x q) (U q) _ (l q) =
    if decide (1 ≤ (options (x q) (U q) (l q) (fun f => c (q,f))).length) then
      (options (x q) (U q) (l q) (fun f => c (q,f)))[0]?.getD [] else l q
  unfold move
  cases options (x q) (U q) (l q) (fun f => c (q,f)) <;> simp

lemma filterSize (p : Arc → Bool) (l : Chosen) :
    (bitEncode (l.filter p)).length ≤ (bitEncode l).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases h : p a <;> simp only [List.filter_cons,h,if_true, Bool.false_eq_true,if_false,
      bitEncode_cons,List.length_append] <;> omega

lemma addSize {x : Bits} {t U l : Chosen} (h : t ∈ adds x U l) :
    (bitEncode t).length ≤ (bitEncode l).length + (bitEncode U).length := by
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
  have a := elemSize U f (List.mem_filter.mp hf).1
  rw [bitEncode_cons,List.length_append]
  omega

lemma moveSize (x : Bits) (U l : Chosen) (c : Arc → ℕ) :
    (bitEncode (move x U c l)).length ≤ (bitEncode l).length + 2*(bitEncode U).length := by
  by_cases nil : options x U l c = []
  · simp [move,nil]
  have h : move x U c l ∈ options x U l c := by
    unfold move
    cases t : options x U l c with
    | nil => contradiction
    | cons => simp
  rcases List.mem_append.mp h with h|h
  · have g := addSize h
    omega
  obtain ⟨e,he,hr⟩ := List.mem_flatMap.mp h
  obtain ⟨f,hf,hs⟩ := List.mem_flatMap.mp hr
  have a := elemSize U f (List.mem_filter.mp hf).1
  have le : (bitEncode (dropEdge l e)).length ≤ (bitEncode l).length := filterSize _ _
  rcases List.mem_append.mp hs with g|g
  · have t := addSize g
    simp only [bitEncode_cons,List.length_append] at t
    omega
  · split at g
    · rw [List.mem_singleton.mp g,bitEncode_cons,List.length_append]
      omega
    · simp at g

lemma scanSize (x : Bits) (U l : Chosen) (c : Arc → ℕ) (fuel : Bits) :
    (bitEncode (fuel.foldl (fun s _ => move x U c s) l)).length ≤
    (bitEncode l).length + 2*fuel.length*(bitEncode U).length := by
  induction fuel generalizing l with
  | nil => simp
  | cons a t ih =>
    rw [List.foldl_cons,List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_mul]
    apply (ih _).trans
    have j := moveSize x U l c
    omega

theorem polySearch {x : X → Bits} {U : X → Chosen} {c : X × Arc → ℕ}
    (hx : IsPolyTime x) (hu : IsPolyTime U) (hc : IsPolyTime c) :
    IsPolyTime (fun q => search (x q) (U q) (fun f => c (q,f))) := by
  let Q := X × Chosen
  let Z := (Q × Chosen) × Bool
  have j : IsPolyTime (fun p : Z => p) := isPolyTime_id
  have k : IsPolyTime (fun p : Z × Arc => p) := isPolyTime_id
  have step := ptMove (zz00 (pt_fst (pt_fst (pt_fst j))) hx) (pt_snd (pt_fst (pt_fst j)))
    (pt_snd (pt_fst j)) (zz00 (zz02 (pt_fst (pt_fst (pt_fst (pt_fst k)))) (pt_snd k)) hc)
  have loop := isPolyTime_foldlCtx (init:=fun _ : Q => ([] : Chosen))
    (step:=fun p : Z => move (x p.1.1.1) p.1.1.2 (fun f => c (p.1.1.1,f)) p.1.2)
    (isPolyTime_const []) step (Polynomial.C 2 * Polynomial.X * Polynomial.X) (by
      intro q done rem
      have g := scanSize (x q.1) q.2 [] (fun f => c (q.1,f)) done
      rw [bitEncode_nil,List.length_nil,zero_add] at g
      apply g.trans
      rw [Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
        bitEncode_pair,List.length_append,length_delimit,bitEncode_pair,List.length_append]
      have h := list_length_le_bitEncode_length (done ++ rem)
      rw [List.length_append] at h
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))
  exact zz00 (β:=Q × Bits) (zz02 (zz02 isPolyTime_id hu) (zz00 hx (ticksPT 3))) loop

end Extract

/- GearoidDC / Codex. Matrix-native LP row constructor and fee evaluation. -/
namespace Extract
open H3Test H3Bits IMCounter LocalBitstring LocalBitstring.BitstringEncoding
open LocalBitstring.ComplexityTheory PolyTimeLib PolyTimeRatLib RawBridge
open OMA.S_arxiv_1812_05930 Finset
variable {X Y : Type} [BitstringEncoding X] [BitstringEncoding Y]
lemma ptLen {l : X → List Y} (hl : IsPolyTime l) :
    IsPolyTime (fun x => (l x).length) := zz00 hl isPolyTime_listLength
lemma ptHas {l : X → VList} {i : X → ℕ} (hl : IsPolyTime l) (hi : IsPolyTime i) :
    IsPolyTime (fun x => has (l x) (i x)) := by
  have t : IsPolyTime (fun q : X × ℕ => decide (i q.1 = q.2)) :=
    pt_eqNat (zz00 isPolyTime_fst hi) isPolyTime_snd
  exact ptAny hl t
lemma ptInduced {x : X → Bits} {j : X → VList} (hx : IsPolyTime x) (hj : IsPolyTime j) :
    IsPolyTime (fun q => induced (x q) (j q)) := by
  have t : IsPolyTime (fun p : X × Arc => p) := isPolyTime_id
  have s := zz00 (pt_fst t) hj
  exact ptFilter (zz00 hx ptMenu) (ptAnd (ptHas s (pt_fst (pt_snd t))) (ptHas s (pt_snd (pt_snd t))))

lemma ptStar {s : X → Frozen} {i : X → ℕ} (hs : IsPolyTime s) (hi : IsPolyTime i) :
    IsPolyTime (fun q => rawStar (s q) (i q)) := by
  have t : IsPolyTime (fun p : X × ℕ => p) := isPolyTime_id
  have x := pt_fst (zz00 (pt_fst t) hs)
  have a := zz00 (pt_fst t) hi
  have b := pt_snd t
  have r := isPolyTime_ite (ptEntry x a b) (zz00 (zz02 x (zz02 a b)) ptMass) (isPolyTime_const 0)
  exact zz00 (β:=List ℕ) (isPolyTime_mapCtx (pt_snd hs) r) isPolyTime_listSum

lemma ptPow {u : X → ℕ} (hu : IsPolyTime u) (n : ℕ) :
    IsPolyTime (fun q => u q ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact isPolyTime_const 1
  | succ n ih => simp only [pow_succ]; exact pt_mulNat ih hu

lemma ptDenom {x : X → Bits} (hx : IsPolyTime x) : IsPolyTime (fun q => denom (x q)) := by
  have a := pt_addNat (ptLen hx) (isPolyTime_const 1)
  exact pt_addNat (ptPow a 5) (ptPow a 4)

lemma ptScale (k : ℕ) {u : X → ℕ} (h : IsPolyTime u) :
    IsPolyTime (fun x => k*u x) := pt_mulNat (isPolyTime_const k) h

lemma ptRows {P h l : X → ℕ} {e : X → Arc} (p : IsPolyTime P) (a : IsPolyTime h)
    (b : IsPolyTime l) (f : IsPolyTime e) :
    IsPolyTime (fun q => makeRows (P q) (h q) (l q) (e q)) := by
  have zero := isPolyTime_const (α:=X) (0:ℕ)
  have emp := isPolyTime_const (α:=X) ([] : List Row)
  have m := ptScale 8 p
  have n := ptScale 12 p
  have rhs := zz02 (ptScale 10 p) (zz02 m zero)
  have base := ptCons (zz02 (zz02 f (zz02 m n)) rhs)
    (ptCons (zz02 (zz02 f (zz02 n m)) rhs) emp)
  have big := ptCons (zz02 (zz02 f (zz02 m m)) rhs)
    (ptCons (zz02 (zz02 f (zz02 zero m)) (zz02 (ptScale 5 p) (zz02 zero m))) emp)
  have tangent := ptCons (zz02 (zz02 f (zz02 (ptScale 20 (pt_subNat p a))
    (ptScale 20 (pt_subNat p b)))) rhs) emp
  have cond := ptAnd (pt_leNat (pt_addNat p (isPolyTime_const 1)) (pt_addNat a b))
    (pt_leNat (ptScale 100 a) (ptScale 53 p))
  have extra := isPolyTime_ite (pt_leNat (pt_addNat (ptScale 1003 p) (isPolyTime_const 1))
    (ptScale 1000 (pt_addNat a b))) big (isPolyTime_ite cond tangent emp)
  exact isPolyTime_ite (pt_leNat b a) (zz00 (β:=List Row × List Row)
    (zz02 base extra) isPolyTime_append) emp

theorem ptAsk : IsPolyTime (fun q : Ask => ask q.1.1 q.1.2 q.2) := by
  have i : IsPolyTime (fun q : Ask => q) := isPolyTime_id
  have t : IsPolyTime (fun q : Ask × Arc => q) := isPolyTime_id
  have s := pt_fst (pt_fst (pt_fst t))
  have e := pt_snd t
  have r := ptRows (ptDenom (pt_fst s)) (ptStar s (pt_fst e)) (ptStar s (pt_snd e)) e
  have x := pt_fst (pt_fst (pt_fst i))
  exact zz02 (zz02 x (pt_snd i))
    (isPolyTime_flatMapCtx (ptInduced x (pt_snd (pt_fst i))) r)

lemma ptFeePart {x : X → Bits} {e : X → Arc} {r : X → Row}
    (hx : IsPolyTime x) (he : IsPolyTime e) (hr : IsPolyTime r) :
    IsPolyTime (fun q => feePart (x q) (e q) (r q)) := by
  have p := pt_fst (pt_fst hr)
  have v := pt_snd p
  have w := pt_snd (pt_snd hr)
  have zero := isPolyTime_const (α:=X) (0:ℕ)
  have one := isPolyTime_const (α:=X) (1:ℕ)
  exact pt_addNat (isPolyTime_ite (ptClash hx p he) (pt_fst w) zero)
    (pt_mulNat (pt_addNat (isPolyTime_ite (ptEntry hx v (pt_fst he)) one zero)
      (isPolyTime_ite (ptEntry hx v (pt_snd he)) one zero)) (pt_snd w))

theorem ptFee : IsPolyTime (fun q : Request × Arc => rawFee q.1 q.2) := by
  have t : IsPolyTime (fun p : (Request × Arc) × ℕ => p) := isPolyTime_id
  have z := pt_fst (pt_fst t)
  have i := zz02 z (pt_snd t)
  have g := pt_mulNat (zz00 i ptDebts)
    (ptFeePart (pt_fst (pt_fst z)) (pt_snd (pt_fst t)) (zz00 i ptAtom))
  exact zz00 (β:=List ℕ)
    (isPolyTime_mapCtx (zz00 isPolyTime_fst ptIndices) g) isPolyTime_listSum

theorem ptImprove : IsPolyTime (fun q : Request × VList => improve q.1 q.2) := by
  have t : IsPolyTime (fun p : Request × VList => p) := isPolyTime_id
  have u : IsPolyTime (fun p : (Request × VList) × Arc => p) := isPolyTime_id
  have x := pt_fst (pt_fst (pt_fst t))
  unfold improve
  exact polySearch (c:=fun p : (Request × VList) × Arc => rawFee p.1.1 p.2) x (ptInduced x (pt_snd t))
    (zz00 (β:=Request × Arc) (zz02 (pt_fst (pt_fst u)) (pt_snd u)) ptFee)

end Extract

/- GearoidDC / Codex. Single scan since all residual loads decrease. -/
namespace Extract
open H3Test H3Bits IMCounter LocalBitstring LocalBitstring.BitstringEncoding
open LocalBitstring.ComplexityTheory PolyTimeLib PolyTimeRatLib RawBridge
open OMA.S_arxiv_1812_05930 Finset

variable {X Y : Type} [BitstringEncoding X] [BitstringEncoding Y]
lemma ptNear {x : X → Bits} {i : X → ℕ} {e : X → Arc}
    (hx : IsPolyTime x) (hi : IsPolyTime i) (he : IsPolyTime e) :
    IsPolyTime (fun q => near (x q) (i q) (e q)) :=
  ptOr (ptEntry hx hi (pt_fst he)) (ptEntry hx hi (pt_snd he))

lemma ptBlocked {x : X → Bits} {i : X → ℕ} {l : X → Chosen}
    (hx : IsPolyTime x) (hi : IsPolyTime i) (hl : IsPolyTime l) :
    IsPolyTime (fun q => (l q).any (near (x q) (i q))) := by
  have h : IsPolyTime (fun t : X × Arc => t) := isPolyTime_id
  exact ptAny hl (ptNear (zz00 (pt_fst h) hx) (zz00 (pt_fst h) hi) (pt_snd h))

lemma ptAlive {x : X → Bits} {v : X → VList} {l : X → Chosen}
    (hx : IsPolyTime x) (hv : IsPolyTime v) (hl : IsPolyTime l) :
    IsPolyTime (fun q => alive (x q) (v q) (l q)) := by
  have h : IsPolyTime (fun t : X × ℕ => t) := isPolyTime_id
  exact ptFilter hv (zz00 (ptBlocked (zz00 (pt_fst h) hx) (pt_snd h)
    (zz00 (pt_fst h) hl)) isPolyTime_not)

theorem ptPeelStep : IsPolyTime (fun t : (Bits × Chosen) × Arc => peelStep t.1.1 t.1.2 t.2) := by
  let T := (Bits × Chosen) × Arc
  have h : IsPolyTime (fun t : T => t) := isPolyTime_id
  have x := pt_fst (pt_fst h)
  have l := pt_snd (pt_fst h)
  have e := pt_snd h
  have k : IsPolyTime (fun u : T × Arc => u) := isPolyTime_id
  have cl := ptClash (zz00 (pt_fst k) x) (zz00 (pt_fst k) e) (pt_snd k)
  have f := zz00 (ptAny l cl) isPolyTime_not
  have s := zz02 x (ptAlive x (zz00 x ptVertices) l)
  have test := pt_leNat (pt_addNat (ptScale 11 (ptDenom x)) (isPolyTime_const 1))
    (ptScale 8 (pt_addNat (ptStar s (pt_fst e)) (ptStar s (pt_snd e))))
  exact isPolyTime_ite (ptAnd f test) (ptCons e l) l

lemma peelSize (x : Bits) (l s : Chosen) :
    (bitEncode (l.foldl (peelStep x) s)).length ≤ (bitEncode l).length + (bitEncode s).length := by
  induction l generalizing s with
  | nil => simp [bitEncode_nil]
  | cons p l ih =>
    rw [List.foldl_cons,bitEncode_cons,List.length_append]
    apply (ih (peelStep x s p)).trans
    unfold peelStep
    split
    · rw [bitEncode_cons,List.length_append]; omega
    · omega

theorem ptPeeled : IsPolyTime peeled := by
  have loop := isPolyTime_foldlCtx (init:=fun _ : Bits => ([] : Chosen))
    (step:=fun q : (Bits × Chosen) × Arc => peelStep q.1.1 q.1.2 q.2)
    (isPolyTime_const []) ptPeelStep Polynomial.X (by
      intro x done rem
      rw [Polynomial.eval_X,bitEncode_pair,bitEncode_append,List.length_append,List.length_append]
      have h := peelSize x done []
      rw [bitEncode_nil,List.length_nil] at h
      exact h.trans (by omega))
  exact zz00 (β:=Bits × Chosen) (zz02 isPolyTime_id ptMenu) loop

theorem ptFreeze : IsPolyTime freeze :=
  zz02 isPolyTime_id (ptAlive isPolyTime_id ptVertices ptPeeled)

lemma ptHighs {s : X → Frozen} {v : X → VList} (hs : IsPolyTime s) (hv : IsPolyTime v) :
    IsPolyTime (fun q => highs (s q) (v q)) := by
  have h : IsPolyTime (fun t : X × ℕ => t) := isPolyTime_id
  have u := zz00 (pt_fst h) hs
  exact ptFilter hv (pt_leNat (pt_addNat (ptScale 50075 (ptDenom (pt_fst u))) (isPolyTime_const 1))
    (ptScale 100000 (ptStar u (pt_snd h))))

theorem ptGreedy : IsPolyTime (fun p : Bits × Chosen => p.2.foldl (scan p.1) []) := by
  exact isPolyTime_foldlCtx (init:=fun _ : Bits => ([] : Chosen))
    (step:=fun q : (Bits × Chosen) × Arc => scan q.1.1 q.1.2 q.2)
    (isPolyTime_const []) ptScan Polynomial.X (by
      intro x done rem
      rw [Polynomial.eval_X,bitEncode_pair,bitEncode_append,List.length_append,List.length_append]
      have h := H3Test.scanSize x done []
      rw [bitEncode_nil,List.length_nil] at h
      exact h.trans (by omega))

theorem ptHighPairs : IsPolyTime highPairs := by
  have i : IsPolyTime (fun s : Frozen => s) := isPolyTime_id
  exact zz00 (β:=Bits × Chosen) (zz02 (pt_fst i) (ptInduced (pt_fst i)
    (ptHighs i (pt_snd i)))) ptGreedy

theorem ptResidual : IsPolyTime residual := by
  have h : IsPolyTime (fun p : Frozen × ℕ => p) := isPolyTime_id
  have s := pt_fst h
  have i := pt_snd h
  exact ptFilter (show IsPolyTime (fun p : Frozen => p.2) from isPolyTime_snd) (zz00 (ptAnd
    (ptHas (ptHighs s (pt_snd s)) i) (ptBlocked (pt_fst s) i (zz00 s ptHighPairs))) isPolyTime_not)

end Extract

/- Deterministic covers by deletion. Each private low is selected in
   vertex order, never by powerset search. GearoidDC / Codex. -/
namespace Extract
open H3Test H3Bits IMCounter LocalBitstring LocalBitstring.BitstringEncoding
open LocalBitstring.ComplexityTheory PolyTimeLib PolyTimeRatLib RawBridge
open OMA.S_arxiv_1812_05930 Finset
variable {X : Type} [BitstringEncoding X]
lemma ptSees {x : X → Bits} {r : X → VList} {j : X → ℕ}
    (hx : IsPolyTime x) (hr : IsPolyTime r) (hj : IsPolyTime j) :
    IsPolyTime (fun t => seesSome (x t) (r t) (j t)) := by
  have h : IsPolyTime (fun p : X × ℕ => p) := isPolyTime_id
  exact ptAny hr (ptEntry (zz00 (pt_fst h) hx) (pt_snd h) (zz00 (pt_fst h) hj))

lemma ptMinus {r : X → VList} {i : X → ℕ} (hr : IsPolyTime r) (hi : IsPolyTime i) :
    IsPolyTime (fun t => minus (r t) (i t)) := by
  have h : IsPolyTime (fun p : X × ℕ => p) := isPolyTime_id
  exact ptFilter hr (zz00 (pt_eqNat (pt_snd h) (zz00 (pt_fst h) hi)) isPolyTime_not)

lemma ptUncovered {x : X → Bits} {u r : X → VList}
    (hx : IsPolyTime x) (hu : IsPolyTime u) (hr : IsPolyTime r) :
    IsPolyTime (fun t => uncovered (x t) (u t) (r t)) := by
  have h : IsPolyTime (fun p : X × ℕ => p) := isPolyTime_id
  exact ptFilter hu (zz00 (ptSees (zz00 (pt_fst h) hx)
    (zz00 (pt_fst h) hr) (pt_snd h)) isPolyTime_not)

abbrev Group := (Bits × VList) × VList
theorem ptShrink : IsPolyTime (fun q : (Group × VList) × ℕ =>
    shrink q.1.1.1.1 q.1.1.1.2 q.1.2 q.2) := by
  have j : IsPolyTime (fun p : (Group × VList) × ℕ => p) := isPolyTime_id
  have s := pt_fst (pt_fst (pt_fst j))
  have r := pt_snd (pt_fst j)
  have f := ptMinus r (pt_snd j)
  exact isPolyTime_ite (pt_eqNat (ptLen (ptUncovered (pt_fst s) (pt_snd s) f))
    (isPolyTime_const 0)) f r

lemma minusSize (r : VList) (i : ℕ) :
    (bitEncode (minus r i)).length ≤ (bitEncode r).length := by
  unfold minus
  induction r with
  | nil => simp
  | cons a t ih =>
    cases h : !(decide (a = i)) <;>
      simp only [List.filter_cons,h,if_true,Bool.false_eq_true,if_false,bitEncode_cons,
        List.length_append] <;> omega

lemma shrinkSize (x : Bits) (u r l : VList) :
    (bitEncode (l.foldl (shrink x u) r)).length ≤ (bitEncode r).length := by
  induction l generalizing r with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [List.foldl_cons]
    apply (ih _).trans
    unfold shrink
    split
    · exact minusSize _ _
    · exact le_rfl

theorem ptCenters : IsPolyTime (fun q : Group => centers q.1.1 q.1.2 q.2) := by
  have loop := isPolyTime_foldlCtx (init:=fun p : Group => p.2)
    (step:=fun q : (Group × VList) × ℕ => shrink q.1.1.1.1 q.1.1.1.2 q.1.2 q.2)
    isPolyTime_snd ptShrink Polynomial.X (by
      intro q done rem
      apply le_trans (shrinkSize q.1.1 q.1.2 q.2 done)
      rw [Polynomial.eval_X,bitEncode_pair,List.length_append,length_delimit,bitEncode_pair,
        List.length_append]
      omega)
  exact zz00 (β:=Group × VList) (zz02 isPolyTime_id isPolyTime_snd) loop

theorem ptPrivate : IsPolyTime (fun q : Group => privatePairs q.1.1 q.1.2 q.2) := by
  have h : IsPolyTime (fun t : Group × ℕ => t) := isPolyTime_id
  have v := pt_fst (pt_fst h)
  have a := pt_snd h
  have z := ptUncovered (pt_fst v) (pt_snd v) (ptMinus (zz00 (pt_fst h) ptCenters) a)
  exact isPolyTime_mapCtx ptCenters (zz02 a (pt_getD 0 z (isPolyTime_const 0)))

end Extract

/- GearoidDC / Codex. Enumerate integer budgets and threshold cells.
   Every required prefix is encountered. No loop length is a binary input. -/
namespace Extract
open H3Test H3Bits IMCounter LocalBitstring LocalBitstring.BitstringEncoding
open LocalBitstring.ComplexityTheory PolyTimeLib PolyTimeRatLib RawBridge
open OMA.S_arxiv_1812_05930 Finset
variable {X : Type} [BitstringEncoding X]
lemma ptTrials {x : X → Bits} (hx : IsPolyTime x) :
    IsPolyTime (fun q => trials (x q)) := by
  have g := zz00 (ptCons (isPolyTime_const false) hx) isPolyTime_listIndices
  exact g

lemma ptExtremeArc {s : X → Frozen} {e : X → Arc} (hs : IsPolyTime s)
    (he : IsPolyTime e) : IsPolyTime (fun t => extremeArc (s t) (e t)) :=
  ptAnd (pt_leNat (ptScale 82 (ptDenom (pt_fst hs))) (ptScale 100 (ptStar hs (pt_fst he))))
    (pt_leNat (ptScale 475 (ptDenom (pt_fst hs))) (ptScale 1000 (ptStar hs (pt_snd he))))

theorem ptExtreme : IsPolyTime extremeList := by
  have h : IsPolyTime (fun s : Frozen => s) := isPolyTime_id
  have g : IsPolyTime (fun p : Frozen × Arc => extremeArc p.1 p.2) :=
    ptExtremeArc isPolyTime_fst isPolyTime_snd
  exact zz00 (β:=Bits × Chosen) (zz02 (pt_fst h)
    (ptFilter (ptInduced (pt_fst h) ptResidual) g)) ptGreedy

lemma ptNumber {z : X → Request} {v : X → ℕ} (hz : IsPolyTime z) (hv : IsPolyTime v) :
    IsPolyTime (fun q => num (z q) (v q)) :=
  zz00 (β:=Request × ℕ) (zz02 hz hv) ptNum

lemma ptCheap {s : X → Frozen} {z : X → Request} {v : X → ℕ} (hs : IsPolyTime s)
    (hz : IsPolyTime z) (hv : IsPolyTime v) :
    IsPolyTime (fun t => cheaper (s t) (z t) (v t)) := by
  have h : IsPolyTime (fun p : X × ℕ => p) := isPolyTime_id
  have f := zz00 (pt_fst h) hs
  have p := zz00 (pt_fst h) hz
  have j := pt_snd h
  have le := pt_leNat (ptNumber p j) (ptNumber p (zz00 (pt_fst h) hv))
  exact ptFilter (zz00 hs ptResidual) (ptAnd le
    (ptSees (pt_fst f) (ptHighs f (zz00 f ptResidual)) j))

lemma ptCut {s : X → Frozen} {z : X → Request} {v : X → ℕ} (hs : IsPolyTime s)
    (hz : IsPolyTime z) (hv : IsPolyTime v) :
    IsPolyTime (fun t => cutList (s t) (z t) (v t)) :=
  zz00 (β:=Group) (zz02 (zz02 (pt_fst hs) (ptCheap hs hz hv))
    (ptHighs hs (zz00 hs ptResidual))) ptPrivate

lemma ptInitial {s : X → Frozen} {b : X → ℕ} (hs : IsPolyTime s) (hb : IsPolyTime b) :
    IsPolyTime (fun t => initialPrice (s t) (b t)) :=
  zz00 (β:=Ask) (zz02 (zz02 hs (zz00 hs ptResidual)) hb) ptAsk

theorem ptPrefixes : IsPolyTime prefixes := by
  have h : IsPolyTime (fun z : Frozen × ℕ => z) := isPolyTime_id
  have j : IsPolyTime (fun z : (Frozen × ℕ) × ℕ => z) := isPolyTime_id
  have s := pt_fst (pt_fst j)
  have f := ptCut s (ptInitial s (pt_snd (pt_fst j))) (pt_snd j)
  have g := isPolyTime_mapCtx (zz00 (pt_fst (pt_fst h)) ptVertices) f
  have a := isPolyTime_flatMapCtx (ptTrials (pt_fst (isPolyTime_id (α:=Frozen)))) g
  exact ptCons (isPolyTime_const []) (ptCons ptExtreme a)

end Extract

/- GearoidDC / Codex. The j-th bin, 0-based, has lower endpoint 3j/2000.
   A center larger than (2006-3(j+1))/2000 forces every spoke into
   this bin above 3/2000. All large-edge lows are covered. -/
namespace Extract
open H3Test H3Bits IMCounter LocalBitstring LocalBitstring.BitstringEncoding
open LocalBitstring.ComplexityTheory PolyTimeLib PolyTimeRatLib RawBridge
open OMA.S_arxiv_1812_05930 Finset
variable {X : Type} [BitstringEncoding X]
lemma ptTall {s : X → Frozen} {J : X → VList} {k : X → ℕ}
    (hs : IsPolyTime s) (hj : IsPolyTime J) (hk : IsPolyTime k) :
    IsPolyTime (fun t => tall (s t) (J t) (k t)) := by
  have h : IsPolyTime (fun a : X × ℕ => a) := isPolyTime_id
  have a := zz00 (pt_fst h) hs
  have b := zz00 (pt_fst h) hk
  have d := ptDenom (pt_fst a)
  exact ptFilter hj (pt_leNat (pt_addNat (ptScale 2006 d) (isPolyTime_const 1))
    (pt_addNat (ptScale 2000 (ptStar a (pt_snd h)))
    (pt_mulNat (ptScale 3 (pt_addNat b (isPolyTime_const 1))) d)))

lemma ptBand {s : X → Frozen} {k j : X → ℕ}
    (hs : IsPolyTime s) (hk : IsPolyTime k) (hj : IsPolyTime j) :
    IsPolyTime (fun t => band (s t) (k t) (j t)) := by
  have d := ptDenom (pt_fst hs)
  have a := ptScale 2000 (ptStar hs hj)
  exact ptAnd (pt_leNat (pt_addNat (pt_mulNat (ptScale 3 hk) d) (isPolyTime_const 1)) a)
    (pt_leNat a (pt_mulNat (ptScale 3 (pt_addNat hk (isPolyTime_const 1))) d))

lemma ptBin {s : X → Frozen} {J : X → VList} {m : X → Chosen} {k : X → ℕ}
    (hs : IsPolyTime s) (hj : IsPolyTime J) (hm : IsPolyTime m) (hk : IsPolyTime k) :
    IsPolyTime (fun t => binMatch (s t) (J t) (m t) (k t)) := by
  have h : IsPolyTime (fun a : X × ℕ => a) := isPolyTime_id
  have a := zz00 (pt_fst h) hs
  have b := zz00 (pt_fst h) hk
  have i := pt_snd h
  have r := ptTall hs hj hk
  have p := ptAnd (ptBand a b i) (ptSees (pt_fst a) (zz00 (pt_fst h) r) i)
  have l := ptFilter (ptAlive (pt_fst hs) hj hm) p
  exact zz00 (β:=Group) (zz02 (zz02 (pt_fst hs) l) r) ptPrivate

lemma ptRecovery {s : X → Frozen} {J : X → VList} {z : X → Request}
    (hs : IsPolyTime s) (hj : IsPolyTime J) (hz : IsPolyTime z) :
    IsPolyTime (fun t => recovery (s t) (J t) (z t)) := by
  have m := zz00 (zz02 hz hj) ptImprove
  have h : IsPolyTime (fun a : X × ℕ => a) := isPolyTime_id
  have k := pt_fst h
  have b := ptBin (zz00 k hs) (zz00 k hj) (zz00 k m) (pt_snd h)
  exact ptCons m (isPolyTime_mapCtx (isPolyTime_const (List.range 334)) b)

end Extract

/- GearoidDC / Codex, private H3 extraction. The output stage checks the
   best saturated candidate. No budget or price oracle is a parameter. -/
namespace Extract
open H3Test H3Bits IMCounter LocalBitstring LocalBitstring.BitstringEncoding
open LocalBitstring.ComplexityTheory PolyTimeLib PolyTimeRatLib RawBridge
open OMA.S_arxiv_1812_05930 Finset
theorem ptFailed : IsPolyTime (fun q : Frozen × VList => failed q.1 q.2) := by
  have t : IsPolyTime (fun q : Frozen × VList => q) := isPolyTime_id
  have fs := isPolyTime_mapCtx (ptTrials (pt_fst (pt_fst t))) ptAsk
  exact ptFilter fs (zz00 (β:=Request) isPolyTime_snd ptRejects)

theorem ptPlans : IsPolyTime (fun q : Frozen × Chosen => plans q.1 q.2) := by
  let Q := Frozen × Chosen
  have h : IsPolyTime (fun t : Q => t) := isPolyTime_id
  have s := pt_fst h
  have r := pt_snd h
  have j := ptAlive (pt_fst s) (zz00 s ptResidual) r
  have k : IsPolyTime (fun t : Q × Request => t) := isPolyTime_id
  have b := ptRecovery (zz00 (pt_fst k) s) (zz00 (pt_fst k) j) (pt_snd k)
  have f := isPolyTime_flatMapCtx (zz00 (zz02 s j) ptFailed) b
  have m : IsPolyTime (fun q : Q × Chosen => q.1.2 ++ q.2) :=
    zz00 (β:=Chosen × Chosen) (zz02 (pt_snd isPolyTime_fst) isPolyTime_snd) isPolyTime_append
  exact ptCons r (isPolyTime_mapCtx f m)

theorem ptPool : IsPolyTime pool := by
  have a := ptCons ptHighPairs (isPolyTime_flatMapCtx ptPrefixes ptPlans)
  have m : IsPolyTime (fun p : Bits × Chosen => peeled p.1 ++ p.2) :=
    zz00 (β:=Chosen × Chosen) (zz02 (zz00 isPolyTime_fst ptPeeled) isPolyTime_snd)
      isPolyTime_append
  exact isPolyTime_mapCtx (zz00 ptFreeze a) m

theorem poly : IsPolyTime algorithm :=
  zz00 (β:=Bits × List Chosen) (zz02 isPolyTime_id ptPool) ptEmitPool

theorem machine : Nonempty (Turing.TM2ComputableInPolyTime id id algorithm) :=
  raw_of_isPolyTime poly

end Extract
/- Private split of the R1.H3 solution, GearoidDC / Codex.
   Graph codec adapted from mo-38547 (Apache-2.0), @Aryan-Poonacha,
   @mattdorman and PolyTimeLib contributors. Parallel H3Test infrastructure
   and IMCounter by GearoidDC / Codex. Registration by @ryansolves. -/
namespace H3Bits
lemma range_flatMap_all_le_mo (M m : ℕ) (h : M ≤ m) :
    ((List.range M).flatMap fun k => if decide (k + 1 ≤ m) then [k] else []) = List.range M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih (by omega)]
    have hyes : decide (M + 1 ≤ m) = true := decide_eq_true (by omega)
    rw [hyes]
    simp

lemma verts_range_le (m M : ℕ) (h : m ≤ M) :
    ((List.range M).flatMap fun k => if decide (k + 1 ≤ m) then [k] else []) = List.range m := by
  induction M with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; simp
  | succ M ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_or_eq_of_le h with hlt | heq
    · have hle : m ≤ M := by omega
      have hno : decide (M + 1 ≤ m) = false := decide_eq_false (by omega)
      rw [ih hle, hno]
      simp
    · rw [heq, range_flatMap_all_le_mo M (M + 1) (Nat.le_succ M), List.range_succ]
      simp

lemma polySqrt_sq (m : ℕ) (inp : List Bool) (hlen : inp.length = m * m) :
    polySqrt inp = m := by
  dsimp only [polySqrt]
  rw [hlen]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hmle : m ≤ m * m := Nat.le_mul_of_pos_right m hm
    have hcongr : ((List.range (m * m)).flatMap fun k =>
        if decide ((k + 1) * (k + 1) ≤ m * m) then [true] else []) =
        ((List.range (m * m)).flatMap fun k =>
          if decide (k + 1 ≤ m) then [k] else []).map (fun _ => true) := by
      rw [List.map_flatMap]
      apply List.flatMap_congr
      intro k _
      have hiff : ((k + 1) * (k + 1) ≤ m * m) ↔ (k + 1 ≤ m) := Nat.mul_self_le_mul_self_iff
      by_cases hk : k + 1 ≤ m
      · simp [hiff.mpr hk, hk]
      · simp [mt hiff.mp hk, hk]
    rw [hcongr, verts_range_le m (m * m) hmle, List.length_map, List.length_range]

lemma getElem?_flatMap_const_mo {α β : Type*} (xs : List α) (r : α → List β) (m : ℕ)
    (hr : ∀ x ∈ xs, (r x).length = m) {i j : ℕ} (hi : i < xs.length) (hj : j < m) :
    (xs.flatMap r)[i * m + j]? = (r xs[i])[j]? := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    have hrx : (r x).length = m := hr x List.mem_cons_self
    cases i with
    | zero =>
      simp only [zero_mul, zero_add, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by omega)]
    | succ i =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      have hge : (r x).length ≤ (i + 1) * m + j := by rw [hrx, Nat.succ_mul]; omega
      rw [List.getElem?_append_right hge, hrx]
      have hsub : (i + 1) * m + j - m = i * m + j := by rw [Nat.succ_mul]; omega
      rw [hsub, List.getElem_cons_succ]
      exact ih (fun y hy => hr y (List.mem_cons_of_mem _ hy)) hi

lemma finRange_map_val_mo (m : ℕ) : (List.finRange m).map Fin.val = List.range m := by
  apply List.ext_getElem
  · simp
  · intro i _ _; simp
end H3Bits

/- Private H3 feasibility test. Credit @GearoidDC. The matching
   characterization is from @ryansolves, reduction R1. -/
namespace H3Test
open OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1 H3Bits Finset
variable {n : ℕ} {G : SimpleGraph (Fin n)} {M N : Finset (Sym2 (Fin n))}
  {s : Chosen} {i j a b : Fin n}

lemma graphLength (G : SimpleGraph (Fin n)) : (graphBits G).length = n*n := by
  classical
  unfold graphBits matrixBits
  rw [List.length_flatMap]
  simp [List.map_const', List.sum_replicate]

lemma dimension (G : SimpleGraph (Fin n)) : polySqrt (graphBits G) = n :=
  polySqrt_sq n _ (graphLength G)

lemma vertices_eq (G : SimpleGraph (Fin n)) :
    vertices (graphBits G) = (List.finRange n).map Fin.val := by
  rw [vertices,dimension,finRange_map_val_mo,vertsUpTo,graphLength]
  exact verts_range_le n (n*n) (by nlinarith)

lemma entry_eq (G : SimpleGraph (Fin n)) (i j : Fin n) :
    entry (graphBits G) i.val j.val = true ↔ G.Adj i j := by
  classical
  rw [entry,dimension]
  let row := fun a : Fin n => (List.finRange n).map fun b => decide (G.Adj a b)
  have eg : graphBits G = (List.finRange n).flatMap row := by rfl
  rw [eg,getElem?_flatMap_const_mo (List.finRange n) row n (by simp [row])
    (by simp : i.val < (List.finRange n).length) j.isLt]
  simp [row,j.isLt]

def code (i j : Fin n) : Arc := (i.val,j.val)

lemma pairs_eq (G : SimpleGraph (Fin n)) :
    pairs (graphBits G) = (List.finRange n).flatMap
      (fun a => (List.finRange n).map fun b => code a b) := by
  simp only [pairs,vertices_eq,List.flatMap_map,List.map_map,Function.comp_def,code]

lemma memPairs {p : Arc} :
    p ∈ pairs (graphBits G) ↔ ∃ i j : Fin n, p = code i j := by
  simp [pairs_eq,List.mem_flatMap,eq_comm]

def hits (G : SimpleGraph (Fin n)) (e f : Sym2 (Fin n)) :=
  ∃ a ∈ e, ∃ b ∈ f, G.Adj a b

def covered (G : SimpleGraph (Fin n)) (M : Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)) :=
  ∃ f ∈ M, hits G e f

lemma clash_eq (G : SimpleGraph (Fin n)) (i j a b : Fin n) :
    clash (graphBits G) (code i j) (code a b) = true ↔ hits G s(i,j) s(a,b) := by
  simp only [clash,code,Bool.or_eq_true,entry_eq,hits,Sym2.mem_iff]
  constructor
  · rintro (((h|h)|h)|h)
    · exact ⟨i,.inl rfl,a,.inl rfl,h⟩
    · exact ⟨i,.inl rfl,b,.inr rfl,h⟩
    · exact ⟨j,.inr rfl,a,.inl rfl,h⟩
    · exact ⟨j,.inr rfl,b,.inr rfl,h⟩
  · rintro ⟨u,hu,v,hv,h⟩
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> tauto

lemma same_eq (i j a b : Fin n) : same (code i j) (code a b) = true ↔ s(i,j) = s(a,b) := by
  unfold same code
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Sym2.eq_iff,Fin.ext_iff]

def Rep (s : Chosen) (M : Finset (Sym2 (Fin n))) : Prop :=
  (∀ p ∈ s, ∃ a b : Fin n, p = code a b ∧ s(a,b) ∈ M) ∧
  ∀ e ∈ M, ∃ a b : Fin n, e = s(a,b) ∧ code a b ∈ s

lemma repCons (h : Rep s M) (i j : Fin n) : Rep (code i j :: s) (insert s(i,j) M) := by
  constructor
  · intro p hp
    rcases List.mem_cons.mp hp with rfl|hs
    · exact ⟨i,j,rfl,mem_insert_self ..⟩
    obtain ⟨a,b,rfl,g⟩ := h.1 _ hs
    exact ⟨a,b,rfl,mem_insert_of_mem g⟩
  · intro e he
    rcases mem_insert.mp he with rfl|hm
    · exact ⟨i,j,rfl,List.mem_cons_self⟩
    obtain ⟨a,b,rfl,g⟩ := h.2 _ hm
    exact ⟨a,b,rfl,List.mem_cons_of_mem _ g⟩

lemma blocked (h : Rep s M) (i j : Fin n) :
    s.any (clash (graphBits G) (code i j)) = true ↔ covered G M s(i,j) := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p,hp,u⟩
    obtain ⟨a,b,rfl,g⟩ := h.1 _ hp
    exact ⟨_,g,(clash_eq ..).mp u⟩
  · rintro ⟨e,he,u⟩
    obtain ⟨a,b,rfl,g⟩ := h.2 _ he
    exact ⟨_,g,(clash_eq ..).mpr u⟩

lemma emit (h : Rep s M) (i j : Fin n) :
    s.any (same (code i j)) = decide (s(i,j) ∈ M) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨p,hp,u⟩
    obtain ⟨a,b,rfl,g⟩ := h.1 _ hp
    rw [(same_eq ..).mp u]
    exact g
  · intro u
    obtain ⟨a,b,g,v⟩ := h.2 _ u
    exact ⟨_,v,(same_eq ..).mpr g⟩

lemma exactOutput (G : SimpleGraph (Fin n)) (h : Rep (chosen (graphBits G)) M) :
    solve (graphBits G) = matchingBits M := by
  unfold solve matchingBits matrixBits
  rw [pairs_eq,List.map_flatMap]
  apply List.flatMap_congr
  intro i hi
  rw [List.map_map]
  apply List.map_congr_left
  intro j hj
  exact emit h i j

end H3Test

namespace H3Test
open OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1 Finset
variable {n : ℕ} {G : SimpleGraph (Fin n)} {M N : Finset (Sym2 (Fin n))}
  {s : Chosen} {i j a b : Fin n}

lemma safeInsert (im : inducedMatching G M) (adj : G.Adj i j)
    (fresh : ¬ covered G M s(i,j)) : inducedMatching G (insert s(i,j) M) := by
  apply induced_iff_endpoints.mpr
  refine ⟨insert_subset (by simpa [edges] using adj) im.1,?_⟩
  intro e he f hf a ha b hb ab
  rcases mem_insert.mp he with rfl|u <;> rcases mem_insert.mp hf with rfl|v
  · rfl
  · exact (fresh ⟨f,v,a,ha,b,hb,ab⟩).elim
  · exact (fresh ⟨e,u,b,hb,a,ha,ab.symm⟩).elim
  · exact (induced_iff_endpoints.mp im).2 e u f v a ha b hb ab

lemma stepSpec (r : Rep s M) (im : inducedMatching G M) (i j : Fin n) :
    ∃ N, Rep (scan (graphBits G) s (code i j)) N ∧ inducedMatching G N ∧
      M ⊆ N ∧ (G.Adj i j → covered G N s(i,j)) := by
  have test : (entry (graphBits G) i.val j.val && !s.any (clash (graphBits G) (code i j))) = true ↔
      G.Adj i j ∧ ¬ covered G M s(i,j) := by
    rw [Bool.and_eq_true,entry_eq,← blocked r]
    cases s.any (clash (graphBits G) (code i j)) <;> simp
  unfold scan
  split
  · rename_i h
    obtain ⟨adj,fresh⟩ := test.mp h
    exact ⟨_,repCons r i j,safeInsert im adj fresh,subset_insert ..,
      fun _ => ⟨_,mem_insert_self ..,i,Sym2.mem_mk_left ..,j,Sym2.mem_mk_right ..,adj⟩⟩
  · rename_i h
    refine ⟨_,r,im,Subset.refl _,?_⟩
    intro adj
    by_contra g
    exact h (test.mpr ⟨adj,g⟩)

lemma runSpec (l : Chosen) (valid : ∀ p ∈ l, ∃ i j : Fin n, p = code i j)
    (r : Rep s M) (im : inducedMatching G M) :
    ∃ N, Rep (l.foldl (scan (graphBits G)) s) N ∧ inducedMatching G N ∧
      M ⊆ N ∧ ∀ i j : Fin n, code i j ∈ l → G.Adj i j → covered G N s(i,j) := by
  induction l generalizing s M with
  | nil => exact ⟨M,r,im,Subset.refl _,by simp⟩
  | cons p l ih =>
    obtain ⟨a,b,rfl⟩ := valid p List.mem_cons_self
    obtain ⟨P,rp,ip,mp,ok⟩ := stepSpec r im a b
    obtain ⟨N,rn,inn,pn,tail⟩ := ih (fun q h => valid q (List.mem_cons_of_mem _ h)) rp ip
    refine ⟨N,rn,inn,mp.trans pn,?_⟩
    intro i j ij adj
    rcases List.mem_cons.mp ij with eq|u
    · have eq1 : i = a := Fin.ext (congrArg Prod.fst eq)
      have eq2 : j = b := Fin.ext (congrArg Prod.snd eq)
      subst i j
      obtain ⟨f,hf,g⟩ := ok adj
      exact ⟨f,pn hf,g⟩
    · exact tail _ _ u adj

def MaximalIM (G : SimpleGraph (Fin n)) (M : Finset (Sym2 (Fin n))) : Prop :=
  inducedMatching G M ∧ ∀ e ∈ edges G, covered G M e

theorem maximal (G : SimpleGraph (Fin n)) :
    ∃ M, MaximalIM G M ∧ solve (graphBits G) = matchingBits M := by
  have init : Rep [] (∅ : Finset (Sym2 (Fin n))) := by simp [Rep]
  obtain ⟨M,r,im,_,all⟩ := runSpec (G:=G) (pairs (graphBits G))
    (fun p hp => memPairs.mp hp) init (by simp [inducedMatching])
  refine ⟨M,⟨im,?_⟩,exactOutput G r⟩
  intro e he
  induction e using Sym2.inductionOn with
  | _ i j =>
    exact all i j (memPairs.mpr ⟨i,j,rfl⟩) (by simpa [edges] using he)

end H3Test

/- Private H3 feasibility test. Credit @GearoidDC. -/
namespace H3Test
open OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1 Finset
variable {n : ℕ} {G : SimpleGraph (Fin n)} {M N : Finset (Sym2 (Fin n))}
  {s : Chosen} {i j a b : Fin n}

lemma atMostOne (h : inducedMatching G N) (a : Fin n) :
    (N.filter fun e => a ∈ e).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro e f he hf
  obtain ⟨em,ae⟩ := mem_filter.mp he
  obtain ⟨fm,af⟩ := mem_filter.mp hf
  obtain ⟨b,rfl⟩ := Sym2.mem_iff_exists.mp af
  have ab : G.Adj a b := by simpa [edges] using h.1 fm
  exact (induced_iff_endpoints.mp h).2 e em _ fm a ae b (Sym2.mem_mk_right ..) ab

theorem maximalBound (m : MaximalIM G M) (h : inducedMatching G N) :
    N.card ≤ 2 * degreeBound G * M.card := by
  classical
  let around (b : Fin n) := (G.neighborFinset b).biUnion fun a => N.filter fun e => a ∈ e
  let touch (f : Sym2 (Fin n)) := f.toFinset.biUnion around
  have cov : N ⊆ M.biUnion touch := by
    intro e he
    obtain ⟨f,hf,a,ae,b,bf,ab⟩ := m.2 e (h.1 he)
    exact mem_biUnion.mpr ⟨f,hf,mem_biUnion.mpr ⟨b,Sym2.mem_toFinset.mpr bf,
      mem_biUnion.mpr ⟨a,(G.mem_neighborFinset ..).mpr ab.symm,mem_filter.mpr ⟨he,ae⟩⟩⟩⟩
  have cap (b : Fin n) : (around b).card ≤ degreeBound G := by
    apply (card_biUnion_le_card_mul _ _ 1 (fun a _ => atMostOne h a)).trans
    rw [Nat.mul_one,G.card_neighborFinset_eq_degree]
    exact G.degree_le_maxDegree b
  rw [Nat.mul_comm _ M.card]
  apply (card_le_card cov).trans
  apply card_biUnion_le_card_mul
  intro f hf
  have c := card_biUnion_le_card_mul f.toFinset around (degreeBound G) (fun b _ => cap b)
  rw [Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeFinset
    (by simpa [edges] using m.1.1 hf : f ∈ G.edgeFinset))] at c
  exact c

end H3Test
namespace H3Test
lemma ticksLength (d : ℕ) (x : Bits) : (ticks d x).length = (x.length+1)^d := by
  induction d with
  | zero => simp [ticks]
  | succ d ih =>
    rw [ticks,List.length_flatMap]
    change ((false :: x).map (fun _ => (ticks d x).length)).sum = _
    rw [List.map_const',List.sum_replicate,smul_eq_mul,List.length_cons,ih,pow_succ']

lemma foldSteps {S : Type} (f : S → S) (l : Bits) (s : S) :
    l.foldl (fun u _ => f u) s = f^[l.length] s := by
  induction l generalizing s with
  | nil => rfl
  | cons _ l ih => rw [List.foldl_cons,ih,List.length_cons,Function.iterate_succ_apply]

lemma stableBy {S : Type} {f : S → S} (ok : S → Prop) (rank : S → ℕ)
    (keep : ∀ s, ok s → ok (f s))
    (drop : ∀ s, ok s → f s = s ∨ rank (f s) < rank s)
    (k : ℕ) (s : S) (hs : ok s) (bound : rank s ≤ k) :
    ok (f^[k] s) ∧ f (f^[k] s) = f^[k] s := by
  induction k generalizing s with
  | zero =>
    exact ⟨hs,(drop s hs).resolve_right (by omega)⟩
  | succ k ih =>
    rcases drop s hs with h|h
    · rw [Function.iterate_fixed h]
      exact ⟨hs,h⟩
    · rw [Function.iterate_succ_apply]
      exact ih (f s) (keep s hs) (by omega)

end H3Test

/- Credit @GearoidDC. Fixed-cost local search from the private transfer
   review, section 2. The potential is insensitive to the numerical gaps
   between successive costs. No particular search step is assumed efficient. -/
namespace H3Test
open Finset
variable {E : Type}

def costRank (U : Finset E) (c : E → ℚ) (e : E) :=
  (U.filter (fun f => c f < c e)).card

def potential (U : Finset E) (c : E → ℚ) (M : Finset E) :=
  (U.card - M.card) * (U.card^2+1) + ∑ e ∈ M, costRank U c e

lemma rankStrict {U : Finset E} {c : E → ℚ} {e f : E}
    (hf : f ∈ U) (less : c f < c e) : costRank U c f < costRank U c e := by
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro i hi
    obtain ⟨iu,h⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨iu,h.trans less⟩
  · intro rev
    exact (lt_irrefl (c f)) (mem_filter.mp (rev (mem_filter.mpr ⟨hf,less⟩))).2

lemma rankTotal (U : Finset E) (c : E → ℚ) {M : Finset E} (s : M ⊆ U) :
    (∑ e ∈ M, costRank U c e) ≤ U.card^2 := by
  rw [sq]
  have h : (∑ e ∈ M, costRank U c e) ≤ ∑ _e ∈ M, U.card :=
    sum_le_sum fun _ _ => card_le_card (filter_subset ..)
  rw [sum_const,smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ (card_le_card s))

lemma potentialBound (U : Finset E) (c : E → ℚ) {M : Finset E} (s : M ⊆ U) :
    potential U c M ≤ (U.card+1)^3 := by
  apply le_trans (add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le U.card M.card))
    (rankTotal U c s))
  nlinarith [Nat.zero_le (U.card^2)]

variable [DecidableEq E]

def Improves (U : Finset E) (c : E → ℚ) (M N : Finset E) :=
  M.card < N.card ∨ ∃ e ∈ M, ∃ f ∈ U, f ∉ M ∧ c f < c e ∧ N = insert f (M.erase e)

lemma potentialDrop {U : Finset E} {c : E → ℚ} {M N : Finset E}
    (ns : N ⊆ U) (step : Improves U c M N) :
    potential U c N < potential U c M := by
  rcases step with grow|⟨e,he,f,hf,out,less,rfl⟩
  · have cnt := card_le_card ns
    have d : U.card-N.card+1 ≤ U.card-M.card := by omega
    have p := Nat.mul_le_mul_right (U.card^2+1) d
    rw [Nat.add_mul,one_mul] at p
    have t := rankTotal U c ns
    unfold potential
    omega
  · have absent : f ∉ M.erase e := fun g => out (mem_erase.mp g).2
    unfold potential
    rw [card_insert_of_notMem absent,card_erase_add_one he,sum_insert absent]
    have h := rankStrict hf less
    have eq := sum_erase_add M (costRank U c) he
    omega

theorem terminal {U : Finset E} {c : E → ℚ} {F : Finset E → Finset E}
    (ok : Finset E → Prop) (sub : ∀ M, ok M → M ⊆ U)
    (keep : ∀ M, ok M → ok (F M))
    (next : ∀ M, ok M → F M = M ∨ Improves U c M (F M))
    {M : Finset E} (init : ok M) :
    let N := F^[(U.card+1)^3] M
    ok N ∧ F N = N := by
  apply stableBy ok (potential U c) keep _ _ _ init (potentialBound U c (sub M init))
  exact fun M h => (next M h).imp_right (potentialDrop (sub _ (keep M h)))

end H3Test

/- GearoidDC / Codex, private H3 feasibility study. A bounded integer
   alternative. Only the graph proof interprets counters as rational prices. -/
namespace IMCounter
open Finset
variable {ι α : Type} (S : Finset ι) (a b : ι → α → ℕ)

lemma picked {d : ι → ℕ} {l : List α} {c : α} (e : pick S a b d l = some c) :
    c ∈ l ∧ score S a d c ≤ score S b d c := by
  induction l with
  | nil => simp [pick] at e
  | cons h t ih =>
    rw [pick] at e
    split at e
    · cases e
      exact ⟨List.mem_cons_self,by assumption⟩
    · exact ⟨List.mem_cons_of_mem _ (ih e).1,(ih e).2⟩

lemma refused {d : ι → ℕ} {l : List α} (e : pick S a b d l = none) :
    ∀ c ∈ l, score S b d c < score S a d c := by
  induction l with
  | nil => simp
  | cons h t ih =>
    rw [pick] at e
    split at e
    · contradiction
    · intro c hc
      rcases List.mem_cons.mp hc with rfl|g
      · exact lt_of_not_ge (by assumption)
      · exact ih e c g

def advance (d : ι → ℕ) (c : α) (i : ι) : ℕ := d i + a i c - b i c

lemma cell {x u v w : ℕ} (h : u ≤ w) (g : v ≤ w) :
    (x+u-v)^2 + 2*x*v ≤ x^2 + 2*x*u + w^2 := by
  by_cases hv : v ≤ x+u
  · have e := Nat.sub_add_cancel hv
    have q : u^2+v^2 ≤ w^2 + 2*u*v := by
      rcases le_total u v with uv|vu <;> nlinarith
    nlinarith [congrArg (fun t : ℕ => t^2) e]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hv)]
    zify at *
    nlinarith [sq_nonneg ((x : ℤ) - v)]

def energy (S : Finset ι) (d : ι → ℕ) : ℕ := ∑ i ∈ S, (d i)^2

lemma step {w : ℕ} {d : ι → ℕ} {c : α}
    (good : score S a d c ≤ score S b d c)
    (bound : ∀ i ∈ S, a i c ≤ w ∧ b i c ≤ w) :
    energy S (advance a b d c) ≤ energy S d + S.card*w^2 := by
  have cmp := sum_le_sum (s:=S) fun i hi =>
    cell (x:=d i) (bound i hi).1 (bound i hi).2
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_assoc,← mul_sum] at cmp
  unfold score at good
  unfold energy advance
  linarith only [cmp,good]

/-- Left is an obstruction, right is a history in reverse order with final debts. -/
def run (cs : List α) : ℕ → (ι → ℕ) ⊕ (List α × (ι → ℕ))
  | 0 => .inr ([],fun _ => 0)
  | t+1 =>
    match run cs t with
    | .inl y => .inl y
    | .inr (l,d) =>
      match pick S a b d cs with
      | none => .inl d
      | some c => .inr (c::l,advance a b d c)

variable {S a b} {cs : List α} {w : ℕ}

theorem invariant (bd : ∀ c ∈ cs, ∀ i ∈ S, a i c ≤ w ∧ b i c ≤ w) (t : ℕ) :
    match run S a b cs t with
    | .inl y => (∀ c ∈ cs, score S b y c < score S a y c) ∧ (∀ i ∈ S, y i ≤ t*w)
    | .inr (l,d) => l.length = t ∧ (∀ c ∈ l, c ∈ cs) ∧
        energy S d ≤ t*(S.card*w^2) ∧
        ∀ i ∈ S, d i ≤ t*w ∧ total a l i ≤ total b l i + d i := by
  induction t with
  | zero => simp [run,energy,total]
  | succ t ih =>
    rw [run]
    cases e : run S a b cs t with
    | inl y =>
      rw [e] at ih
      simp only at ih ⊢
      exact ⟨ih.1,fun i hi => (ih.2 i hi).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
    | inr p =>
      obtain ⟨l,d⟩ := p
      rw [e] at ih
      simp only at ih ⊢
      obtain ⟨len,mem,en,ht⟩ := ih
      cases g : pick S a b d cs with
      | none =>
        exact ⟨refused S a b g,fun i hi =>
          (ht i hi).1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
      | some c =>
        obtain ⟨hc,good⟩ := picked S a b g
        refine ⟨by simp [len],?_,?_,?_⟩
        · intro j hj
          rcases List.mem_cons.mp hj with rfl|h
          · exact hc
          · exact mem _ h
        · rw [Nat.succ_mul]
          exact (step S a b good (bd c hc)).trans (Nat.add_le_add_right en _)
        · intro i hi
          obtain ⟨di,le⟩ := ht i hi
          have uw := (bd c hc i hi).1
          simp only [advance,Nat.succ_mul,total,List.map_cons,List.sum_cons] at le ⊢
          omega

theorem certificate (bd : ∀ c ∈ cs, ∀ i ∈ S, a i c ≤ w ∧ b i c ≤ w)
    (t slack : ℕ) (enough : t*(S.card*w^2) ≤ slack^2) :
    match run S a b cs t with
    | .inl y => (∀ c ∈ cs, score S b y c < score S a y c) ∧ (∀ i ∈ S, y i ≤ t*w)
    | .inr (l,_) => l.length = t ∧ (∀ c ∈ l, c ∈ cs) ∧
        ∀ i ∈ S, total a l i ≤ total b l i + slack := by
  have ok := invariant bd t
  cases e : run S a b cs t with
  | inl y => rw [e] at ok; exact ok
  | inr p =>
    obtain ⟨l,d⟩ := p
    rw [e] at ok
    simp only at ok ⊢
    obtain ⟨len,mem,en,le⟩ := ok
    refine ⟨len,mem,fun i hi => ?_⟩
    have sq := (single_le_sum (f:=fun i => (d i)^2) (fun _ _ => Nat.zero_le _) hi).trans
      (en.trans enough)
    have h : d i ≤ slack := by nlinarith
    exact (le i hi).2.trans (Nat.add_le_add_left h _)

end IMCounter

/- GearoidDC / Codex. Version for IsPolyTime list folds. The entire
   accumulator is a list of actions from the fixed input menu.
   Recompute truncated cumulative debts, without storing a function. -/
namespace IMCounter
open Finset
variable {ι α : Type} (S : Finset ι) (a b : ι → α → ℕ) (cs : List α)

lemma grow (l : List α) (c : α) (i : ι) :
    debt a b (c::l) i ≤ advance a b (debt a b l) c i := by
  simp only [debt,total,List.map_cons,List.sum_cons,advance]
  omega

variable {S a b cs} {w : ℕ}

theorem histInv (bd : ∀ c ∈ cs, ∀ i ∈ S, a i c ≤ w ∧ b i c ≤ w)
    (fuel : List Bool) :
    let l := history S a b cs fuel
    (∀ c ∈ l, c ∈ cs) ∧ energy S (debt a b l) ≤ fuel.length*(S.card*w^2) ∧
    (l.length = fuel.length ∨ pick S a b (debt a b l) cs = none) ∧
    l.length ≤ fuel.length := by
  induction fuel using List.reverseRecOn with
  | nil => simp [history,energy,debt,total]
  | append_singleton f q ih =>
    let l := history S a b cs f
    obtain ⟨mem,en,h,sz⟩ := ih
    have eq : history S a b cs (f ++ [q]) = extend S a b cs l := by
      simp [history,List.foldl_append,l]
    rw [eq]
    simp only [List.length_append,List.length_singleton,extend,Nat.succ_mul]
    cases e : pick S a b (debt a b l) cs with
    | none =>
      exact ⟨mem,le_trans en (Nat.le_add_right ..),Or.inr e,Nat.le_succ_of_le sz⟩
    | some c =>
      obtain ⟨hc,good⟩ := picked S a b e
      have len : l.length = f.length := h.resolve_right (by rw [e]; simp)
      have cmp : energy S (debt a b (c::l)) ≤ energy S (advance a b (debt a b l) c) :=
        sum_le_sum fun i _ => Nat.pow_le_pow_left (grow a b l c i) _
      refine ⟨?_,cmp.trans ((step S a b good (bd c hc)).trans (Nat.add_le_add_right en _)),
        Or.inl (by simp [len]),by simp [len]⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|g
      · exact hc
      · exact mem _ g

theorem historyCertificate (bd : ∀ c ∈ cs, ∀ i ∈ S, a i c ≤ w ∧ b i c ≤ w)
    (fuel : List Bool) (slack : ℕ) (enough : fuel.length*(S.card*w^2) ≤ slack^2) :
    let l := history S a b cs fuel
    (∀ c ∈ l, c ∈ cs) ∧ l.length ≤ fuel.length ∧
    (∀ i ∈ S, debt a b l i ≤ slack) ∧
    (if l.length = fuel.length then ∀ i ∈ S, total a l i ≤ total b l i + slack
     else ∀ c ∈ cs, score S b (debt a b l) c < score S a (debt a b l) c) := by
  let l := history S a b cs fuel
  obtain ⟨mem,en,h,sz⟩ := histInv bd fuel
  have cap (i) (hi : i ∈ S) : debt a b l i ≤ slack := by
    have sq := (single_le_sum (f:=fun i => (debt a b l i)^2) (fun _ _ => Nat.zero_le _) hi).trans
      (en.trans enough)
    nlinarith
  refine ⟨mem,sz,cap,?_⟩
  split
  · intro i hi
    have z := cap i hi
    unfold debt at z
    exact (Nat.sub_le_iff_le_add.mp z).trans (le_of_eq (Nat.add_comm ..))
  · exact refused S a b (h.resolve_left (by assumption))

end IMCounter

-- Private source: exScalar
/- Credit: @GearoidDC with Codex, Endpoint and transfer phase 5.
   Tangent and boundary from Finite.lean. Price generalizes Audit1812.price
   and WeightedRebate.price to a nonunit sum. -/
namespace IM
noncomputable section
lemma tangent {x a b c : ℝ} (hx : 0 < x) (hc : 0 < c) (hab : b*b ≤ 4*a*c) :
    b - c*x ≤ a/x := by
  apply (le_div_iff₀ hx).mpr
  apply (mul_le_mul_iff_right₀ hc).mp
  nlinarith only [sq_nonneg (2*c*x-b),hab]

lemma boundary {h d a b t r : ℝ} (hh : 0 < h) (hd : 0 < d)
    (ht : 0 < t) (hr : 0 < r) (ha : 0 < a) (hb : 0 < b)
    (hs : h+d ≤ t+r) (hl : d ≤ r) (hm : a/(t*t) ≤ b/(r*r)) :
    a/t+b/r ≤ a/h+b/d := by
  have u := tangent (a:=a) (b:=2*a/t) (c:=a/(t*t)) hh
    (by positivity) (by field_simp; linarith)
  have v := tangent (a:=b) (b:=2*b/r) (c:=b/(r*r)) hd
    (by positivity) (by field_simp; linarith)
  have u' : a/(t*t)*t = a/t := by field_simp
  have v' : b/(r*r)*r = b/r := by field_simp
  rw [mul_div_assoc] at u v
  linarith only [u,v,u',v',mul_le_mul_of_nonneg_left hs
    (show 0 ≤ a/(t*t) by positivity),mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hl)]

lemma price {h l t a b d : ℝ} (hp : 0 < h) (lp : 0 < l) (budget : h+l ≤ t)
    (ap : 0 < a) (bp : 0 < b) (tp : 0 < t) (disc : (d*t-a-b)^2 ≤ 4*a*b) :
    d ≤ a*(1/h) + b*(1/l) := by
  have P : 0 ≤ a*l^2+b*h^2-(d*t-a-b)*h*l := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4*a by linarith)
    nlinarith only [sq_nonneg (2*a*l-(d*t-a-b)*h),
      mul_le_mul_of_nonneg_right disc (sq_nonneg h)]
  have U := mul_le_mul_of_nonneg_right budget
    (add_nonneg (mul_nonneg ap.le lp.le) (mul_nonneg bp.le hp.le))

  field_simp
  apply (mul_le_mul_iff_right₀ tp).mp
  nlinarith only [P,U]

def stay (u v : ℝ) := min 1 (max 0 ((5/4-max u v)*(8/3)))
def extra (v : ℝ) := max 0 (1-4*v)
def rate (h l : ℝ) := if h+l ≤ 1.003 then min 2 (1.25*(1/h))
  else min 2 (0.625*(1/h+1/l))
def boost (h l : ℝ) := if h+l ≤ 1.003 ∧ 0.50075 < h then 1.25*(1/l) else 0
def third (h l : ℝ) := if 0.82 ≤ h ∧ 0.475 ≤ l then 1.25*(1/l)
  else if 0.19 < l then rate h l else 0

def rows (h l u v : ℝ) : Prop :=
  0 ≤ u ∧ 0 ≤ v ∧ 1.25 ≤ u+1.5*v ∧ 1.25 ≤ v+1.5*u ∧
  (1.003 < h+l → 1.25 ≤ u+v ∧ 0.625 ≤ v) ∧
  (h+l ≤ 1.003 → 1 < h+l → h ≤ 0.53 → 2 ≤ u*(1/h)+v*(1/l))

lemma blend {X Y u v : ℝ} (ord : X ≤ Y) (xp : 0 ≤ X)
    (a : 1.25 ≤ u+1.5*v) (b : 1.25 ≤ v+1.5*u)
    {r : ℝ} (lo : r ≤ v) (_hi : r ≤ 0.5) :
    min (0.5*X+0.5*Y) ((1.25-1.5*r)*X+r*Y) ≤ u*X+v*Y := by
  by_cases hv : 0.5 ≤ v
  · apply min_le_of_left_le
    linarith only [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr ord),
      mul_le_mul_of_nonneg_right (show 1 ≤ u+v by linarith) xp]
  rcases le_total Y (1.5*X) with g|g
  · apply min_le_of_left_le
    linarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hv)) (sub_nonneg.mpr g),
      mul_le_mul_of_nonneg_right a xp]
  · apply min_le_of_right_le
    linarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr g),
      mul_le_mul_of_nonneg_right a xp]

lemma row_rate {h l u v : ℝ} (lp : 0 < l) (ord : l ≤ h) (r : rows h l u v) :
    rate h l ≤ u*(1/h)+v*(1/l) := by
  have hp := lp.trans_le ord
  have xy := div_le_div_of_nonneg_left zero_le_one lp ord
  have xp : 0 ≤ 1/h := by positivity
  obtain ⟨_,vn,a,b,c,d⟩ := r
  unfold rate
  split
  · rename_i s
    by_cases z : 1 < h+l ∧ h ≤ 0.53
    · exact min_le_of_left_le (d s z.1 z.2)
    have half : 2 ≤ 0.5*(1/h)+0.5*(1/l) := by
      by_cases t : h+l ≤ 1
      · exact price hp lp t (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have f := boundary (a:=1) (b:=1) (t:=0.53) (r:=0.473) hp lp (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by linarith) (by by_contra g; exact z ⟨by linarith, by linarith⟩) (by norm_num)
      linarith only [f]
    have w := blend xy xp a b vn (by norm_num)
    rw [min_le_iff] at w
    rcases w with w|w
    · exact min_le_of_left_le (half.trans w)
    · apply min_le_of_right_le
      linarith only [w]
  · rename_i s
    obtain ⟨j,k⟩ := c (lt_of_not_ge s)
    apply min_le_of_right_le
    linarith only [mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr xy),
      mul_le_mul_of_nonneg_right j xp]

end
end IM

-- Private source: exBackbone
-- Read-only source snapshot of GearoidDC's im-lean-1812 proof modules, with imports combined.

-- Segment.lean
namespace IM
noncomputable section

/- A single interpolation for both price orders. The shorter interval is
   adapted from SharpTransfer.interpolate and the phase 6 conclusion. -/
lemma segment {X Y u v d e b : ℝ} (xp : 0 ≤ X) (yp : 0 ≤ Y) (bp : 0 ≤ b)
    (vn : 0 ≤ v) (un : 0 ≤ u) (a : 1.25 ≤ u+1.5*v) (c : 1.25 ≤ v+1.5*u)
    (small : max u v ≤ 0.875 → 2.48 ≤ u*X+v*Y+0.15*d+0.09*e)
    (left : 2.48 ≤ 0.875*X+0.25*Y+0.15*d+0.09*e)
    (right : 2.48 ≤ 1.25*X+0.15*b+0.09*e)
    (other : 2.48 ≤ 1.25*Y+0.09*e)
    (xy : X ≤ Y) (bb : b ≤ 1.25*Y) :
    2.48 ≤ u*X+v*Y + 0.15*(stay u v*d + extra v*b)+0.09*e := by
  have eb := mul_nonneg (show 0 ≤ extra v from le_max_left ..) bp
  by_cases sm : max u v ≤ 0.875
  · have eq : stay u v = 1 := min_eq_left (le_max_of_le_right (by linarith))
    rw [eq]
    linarith only [small sm,eb]
  let t := stay u v
  have t0 : 0 ≤ t := le_min zero_le_one (le_max_left ..)
  have t1 : t ≤ 1 := min_le_left ..
  have hi : 1.25-0.375*t ≤ max u v := by
    have eq : t = max 0 ((5/4-max u v)*(8/3)) := min_eq_right
      (max_le (by norm_num) (by linarith))
    rw [eq]
    linarith only [le_max_right (0:ℝ) ((5/4-max u v)*(8/3))]
  have lo : t ≤ 4*v ∧ t ≤ 4*u := by
    have z : (5/4-max u v)*(8/3) ≤ 4*v ∧ (5/4-max u v)*(8/3) ≤ 4*u := by
      constructor <;> linarith [le_max_left u v,le_max_right u v]
    exact ⟨min_le_of_right_le (max_le (by linarith) z.1),
      min_le_of_right_le (max_le (by linarith) z.2)⟩
  have p := mul_le_mul_of_nonneg_left left t0
  rcases le_total v u with m|m
  · rw [max_eq_left m] at hi
    have pay : (0.25*t)*Y + 0.15*(1-t)*b ≤ v*Y + 0.15*extra v*b := by
      have g := mul_le_mul_of_nonneg_left bb (sub_nonneg.mpr lo.1)
      have j := mul_le_mul_of_nonneg_right
        (show 1-4*v ≤ extra v from le_max_right ..) bp
      linarith only [g,j,mul_nonneg (sub_nonneg.mpr lo.1) yp]
    linarith only [p,pay,mul_le_mul_of_nonneg_right hi xp,
      mul_le_mul_of_nonneg_left right (sub_nonneg.mpr t1)]
  · rw [max_eq_right m] at hi
    linarith only [p,eb,mul_le_mul_of_nonneg_right hi yp,
      mul_le_mul_of_nonneg_right lo.2 xp, mul_le_mul_of_nonneg_left xy t0,
      mul_le_mul_of_nonneg_left other (sub_nonneg.mpr t1)]

end
end IM

-- Large.lean
namespace IM
noncomputable section

lemma large {h l u v : ℝ} (lp : 0 < l) (ord : l ≤ h) (hh : h ≤ 1)
    (low : l ≤ 0.50075) (hs : h+l ≤ 11/8) (big : 1.003 < h+l)
    (r : rows h l u v) :
    2.48 ≤ u*(1/h)+v*(1/l) + 0.15*(stay u v * rate h l + extra v * boost h l)
      + 0.09*third h l := by
  have hp := lp.trans_le ord
  have X : 1 ≤ 1/h := (le_div_iff₀ hp).mpr (by linarith)
  have Y : 1.997 ≤ 1/l := (le_div_iff₀ lp).mpr (by linarith)
  obtain ⟨un,vn,_,_,f,_⟩ := r
  obtain ⟨uv,vf⟩ := f big
  have R : 0.625*(1/h+1/l) ≤ u*(1/h)+v*(1/l) := by
    linarith only [mul_nonneg (sub_nonneg.mpr vf)
      (sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one lp ord)),
      mul_le_mul_of_nonneg_right uv (show 0 ≤ 1/h by positivity)]
  have bd := boundary (a:=1) (b:=1) (t:=0.87425) hp lp (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by linarith) low (by norm_num)
  have D : 1.963 ≤ rate h l := by
    rw [rate,if_neg (not_le.mpr big)]
    exact le_min (by norm_num) (by linarith only [bd])
  have st : 0 ≤ stay u v := le_min zero_le_one (le_max_left ..)
  have ex : boost h l = 0 := if_neg (fun g => (not_le.mpr big) g.1)
  rw [ex,mul_zero,add_zero]
  by_cases tiny : l ≤ 0.19
  · have tt : third h l = 0 := by
      rw [third,if_neg (by rintro ⟨_,a⟩; linarith),if_neg (by linarith)]
    have y : 5 ≤ 1/l := (le_div_iff₀ lp).mpr (by linarith)
    rw [tt]
    linarith only [R,y,X,mul_le_mul_of_nonneg_left D st,st]
  have E : 1.963 ≤ third h l := by
    unfold third
    split
    · linarith
    · rw [if_pos (lt_of_not_ge tiny)]
      exact D
  by_cases m : max u v ≤ 0.875
  · have eq : stay u v = 1 := min_eq_left (le_max_of_le_right (by linarith))
    rw [eq]
    by_cases k : 0.82 ≤ h ∧ 0.475 ≤ l
    · rw [third,if_pos k]
      linarith only [R,bd,D,Y]
    have p : 2 ≤ 0.625*(1/h+1/l) := by
      by_cases a : h < 0.82
      · have z : 1.21 ≤ 1/h := (le_div_iff₀ hp).mpr (by linarith)
        linarith
      have j : l ≤ 0.475 := le_of_not_gt fun t => k ⟨le_of_not_gt a,t.le⟩
      have g := boundary (a:=1) (b:=1) (t:=0.9) hp lp (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by linarith) j (by norm_num)
      linarith only [g]
    have eqd : rate h l = 2 := by rw [rate,if_neg (not_le.mpr big),min_eq_left p]
    rw [third,if_neg k,if_pos (lt_of_not_ge tiny),eqd]
    linarith only [p,R]
  have bound : 1.25-0.375*stay u v ≤ max u v := by
    rw [stay,min_eq_right (max_le (by norm_num) (by linarith))]
    linarith only [le_max_right (0:ℝ) ((5/4-max u v)*(8/3))]
  have st1 : stay u v ≤ 1 := min_le_left ..
  have pay := mul_le_mul_of_nonneg_left D st
  have x := mul_le_mul_of_nonneg_left X un
  have y := mul_le_mul_of_nonneg_left Y vn
  rcases le_total u v with a|a
  · rw [max_eq_right a] at bound
    linarith only [x,y,uv,st1,bound,pay,E]
  · rw [max_eq_left a] at bound
    linarith only [x,y,vf,st1,bound,pay,E]

end
end IM

-- Ordinary.lean
namespace IM
noncomputable section

lemma ordinaryCorners {h l : ℝ} (lp : 0 < l) (ord : l ≤ h) (hh : h ≤ 1)
    (low : l ≤ 0.50075) (hs : h+l ≤ 1.003) :
    (2.48 ≤ 0.875*(1/h)+0.25*(1/l)+0.15*rate h l+0.09*third h l) ∧
    (2.48 ≤ 1.25*(1/h)+0.15*boost h l+0.09*third h l) ∧
    (2.48 ≤ 1.25*(1/l)+0.09*third h l) ∧
    ((rate h l = 2 ∧ third h l = 2) ∨
      2.48 ≤ 0.5*(1/h)+0.5*(1/l)+0.15*rate h l+0.09*third h l) := by
  have hp := lp.trans_le ord
  have X : 1 ≤ 1/h := (le_div_iff₀ hp).mpr (by linarith)
  have Y : 1.997 ≤ 1/l := (le_div_iff₀ lp).mpr (by linarith)
  have bk : 2.48 ≤ 1.25*(1/h) + 0.15*boost h l + 0.09*third h l := by
    rw [boost]
    split
    · by_cases tiny : l ≤ 0.19
      · have j := boundary (a:=1.25) (b:=0.1875) (t:=0.813) hp lp (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by linarith) tiny (by norm_num)
        rw [third,if_neg (by rintro ⟨_,k⟩; linarith),if_neg (by linarith)]
        simp only [div_eq_mul_inv] at j ⊢
        linarith only [j]
      rw [third,if_neg (by rintro ⟨a,b⟩; linarith),if_pos (lt_of_not_ge tiny),rate,if_pos hs]
      rcases le_total (2:ℝ) (1.25*(1/h)) with g|g
      · rw [min_eq_left g]
        have j := price (a:=1.25) (b:=0.1875) (d:=2.30) hp lp hs
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        linarith only [j]
      · rw [min_eq_right g]
        have j := price (a:=1.3625) (b:=0.1875) (d:=2.48) hp lp hs
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        linarith only [j]
    · rename_i k
      have g : h ≤ 0.50075 := le_of_not_gt (fun z => k ⟨hs,z⟩)
      have j : 1.997 ≤ 1/h := (le_div_iff₀ hp).mpr (by linarith)
      rw [third,if_neg (by rintro ⟨a,b⟩; linarith),rate,if_pos hs,min_eq_left (by linarith)]
      split <;> linarith
  refine ⟨?_,bk,?_,?_⟩
  · rw [third,if_neg (by rintro ⟨a,b⟩; linarith),rate,if_pos hs]
    split
    · rcases le_total (2:ℝ) (1.25*(1/h)) with g|g
      · rw [min_eq_left g]
        have j := price (a:=0.875) (b:=0.25) (d:=2) hp lp hs
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        linarith only [j]
      · rw [min_eq_right g]
        have j := price (a:=1.175) (b:=0.25) (d:=2.48) hp lp hs
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        linarith only [j]
    · rename_i k
      have j := boundary (a:=0.875) (b:=0.25) (t:=0.813) hp lp (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by linarith) (le_of_not_gt k) (by norm_num)
      have d : 1.25 ≤ min 2 (1.25*(1/h)) := le_min (by norm_num) (by linarith)
      simp only [div_eq_mul_inv] at j d ⊢
      linarith only [j,d]
  · rw [third,if_neg (by rintro ⟨a,b⟩; linarith),rate,if_pos hs]
    have d : 1.25 ≤ min 2 (1.25*(1/h)) := le_min (by norm_num) (by linarith)
    split <;> linarith
  · rw [third,if_neg (by rintro ⟨a,b⟩; linarith),rate,if_pos hs]
    split
    · rcases le_total (2:ℝ) (1.25*(1/h)) with g|g
      · rw [min_eq_left g]
        exact .inl ⟨rfl,rfl⟩
      · rw [min_eq_right g]
        right
        have j := price (a:=0.8) (b:=0.5) (d:=2.48) hp lp hs
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        linarith only [j]
    · rename_i k
      right
      have y : 5 ≤ 1/l := (le_div_iff₀ lp).mpr (by linarith)
      have d : 1.25 ≤ min 2 (1.25*(1/h)) := le_min (by norm_num) (by linarith)
      linarith

theorem pointwise {h l u v : ℝ} (lp : 0 < l) (ord : l ≤ h) (hh : h ≤ 1)
    (low : l ≤ 0.50075) (hs : h+l ≤ 11/8) (r : rows h l u v) :
    2.48 ≤ u*(1/h)+v*(1/l) + 0.15*(stay u v * rate h l + extra v * boost h l)
      + 0.09*third h l := by
  rcases le_or_gt (h+l) 1.003 with s|s
  · have hp := lp.trans_le ord
    have xy := div_le_div_of_nonneg_left zero_le_one lp ord
    have xp : 0 ≤ 1/h := by positivity
    have yp : 0 ≤ 1/l := by positivity
    have b : 0 ≤ boost h l ∧ boost h l ≤ 1.25*(1/l) := by
      unfold boost
      split <;> constructor <;> linarith
    obtain ⟨p,q,w,g⟩ := ordinaryCorners lp ord hh low s
    have rr := row_rate lp ord r
    obtain ⟨un,vn,a,c,_,_⟩ := r
    refine segment xp yp b.1 vn un a c ?_ p q w xy b.2
    intro sm
    rcases g with ⟨d,e⟩|f
    · linarith only [d,e,rr]
    have lo : 0.25 ≤ v := by linarith [le_max_left u v]
    have z := blend xy xp a c lo (by norm_num)
    rw [min_le_iff] at z
    rcases z with z|z <;> linarith only [p,f,z]
  · exact large lp ord hh low hs s r

end
end IM

-- Average.lean

/- Credit: @GearoidDC. Weighted summation adapted from phase 5 Threshold
   and phase 2 Charge. Exact finite interpolation at all breakpoints. -/
namespace IM
open Finset
noncomputable section

lemma piecewise (P : Finset ℝ) (F : ℝ → ℝ)
    (step : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      (∀ x ∈ P, ¬ (a < x ∧ x < b)) → F b ≤ F a) :
    F 1 ≤ F 0 := by
  classical
  suffices ∀ S : Finset ℝ, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      (∀ x ∈ P, a < x → x < b → x ∈ S) → F b ≤ F a from
    this P 0 1 le_rfl zero_lt_one le_rfl (fun _ hx _ _ => hx)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro a b ha hab hb sub
    by_cases ok : ∀ x ∈ P, ¬ (a < x ∧ x < b)
    · exact step a b ha hab hb ok
    push Not at ok
    obtain ⟨x,hx,ax,xb⟩ := ok
    have smaller := ih (S.erase x) (erase_ssubset (sub x hx ax xb))
    apply le_trans (b := F x)
    · exact smaller x b (ha.trans ax.le) xb hb fun y hy xy yb =>
        mem_erase.mpr ⟨xy.ne',sub y hy (ax.trans xy) yb⟩
    · exact smaller a x ha ax (xb.le.trans hb) fun y hy ay yx =>
        mem_erase.mpr ⟨yx.ne,sub y hy ay (yx.trans xb)⟩

lemma sweep {ι : Type} (S : Finset ι) (s t A B : ι → ℝ) (Q : ℝ)
    (valid : ∀ i ∈ S, 0 ≤ s i ∧ s i ≤ 1 ∧ 0 ≤ t i)
    (bill : ∀ z : ℝ, 0 < z → z < 1 →
      (∑ i ∈ S, ((if z < s i then A i else 0) + (if t i < z then B i else 0))) ≤ Q) :
    (∑ i ∈ S, (s i*A i+max 0 (1-t i)*B i)) ≤ Q := by
  classical
  let F (z : ℝ) := (∑ i ∈ S, (min z (s i)*A i+max 0 (z-t i)*B i))-z*Q
  have cmp : F 1 ≤ F 0 := by
    apply piecewise (S.image s ∪ S.image t)
    intro a b ha ab hb clear
    let z := (a+b)/2
    have az : a < z := by unfold z; linarith
    have zb : z < b := by unfold z; linarith
    have h := mul_le_mul_of_nonneg_left (bill z (ha.trans_lt az) (zb.trans_le hb))
      (sub_nonneg.mpr ab.le)
    rw [mul_sum] at h
    have eq : (∑ i ∈ S, (min b (s i)*A i+max 0 (b-t i)*B i)) -
        (∑ i ∈ S, (min a (s i)*A i+max 0 (a-t i)*B i)) =
        ∑ i ∈ S, (b-a)*((if z < s i then A i else 0)+(if t i < z then B i else 0)) := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i hi
      have g := clear _ (mem_union_left _ (mem_image_of_mem s hi))
      have j := clear _ (mem_union_right _ (mem_image_of_mem t hi))
      have ds : min b (s i)-min a (s i) = if z < s i then b-a else 0 := by
        by_cases k : s i ≤ a
        · rw [min_eq_right (k.trans ab.le),min_eq_right k,if_neg (by linarith),sub_self]
        · have u : b ≤ s i := le_of_not_gt fun w => g ⟨lt_of_not_ge k,w⟩
          rw [min_eq_left u,min_eq_left (ab.le.trans u),if_pos (by linarith)]
      have dt : max 0 (b-t i)-max 0 (a-t i) = if t i < z then b-a else 0 := by
        by_cases k : t i ≤ a
        · rw [max_eq_right (by linarith : 0 ≤ b-t i),max_eq_right (sub_nonneg.mpr k),
            if_pos (by linarith)]
          ring
        · have u : b ≤ t i := le_of_not_gt fun w => j ⟨lt_of_not_ge k,w⟩
          rw [max_eq_left (sub_nonpos.mpr u),max_eq_left (by linarith : a-t i ≤ 0),
            if_neg (by linarith),sub_self]
      have m := congrArg (· * A i) ds
      have n := congrArg (· * B i) dt
      simp only [ite_mul,zero_mul] at m n
      simp only [mul_add,mul_ite,mul_zero]
      linarith only [m,n]
    unfold F
    linarith only [h,eq]
  have one : F 1 = (∑ i ∈ S, (s i*A i+max 0 (1-t i)*B i))-Q := by
    unfold F
    rw [one_mul]
    congr 1
    exact sum_congr rfl fun i hi => by rw [min_eq_right (valid i hi).2.1]
  have zero : F 0 = 0 := by
    unfold F
    rw [zero_mul,sub_zero]
    exact sum_eq_zero fun i hi => by
      rw [min_eq_left (valid i hi).1,max_eq_left (sub_nonpos.mpr (valid i hi).2.2)]
      ring
  rw [one,zero] at cmp
  exact sub_nonpos.mp cmp

end
end IM

-- Sum.lean
namespace IM
open Finset
noncomputable section

def bill (h l u v z : ℝ) :=
  (if z < stay u v then rate h l else 0) +
  (if 4*v < z then boost h l else 0)

/- The normalized threshold is four times the low-price cutoff. -/
theorem weighted {ι : Type} (S : Finset ι) (x h l u v : ι → ℝ) (Q K : ℝ)
    (valid : ∀ i ∈ S, 0 ≤ x i ∧ 0 < l i ∧ l i ≤ h i ∧ h i ≤ 1 ∧
        l i ≤ 0.50075 ∧ h i+l i ≤ 11/8 ∧ rows (h i) (l i) (u i) (v i))
    (base : (∑ i ∈ S, x i*(u i*(1/h i)+v i*(1/l i))) ≤ Q)
    (steps : ∀ z : ℝ, 0 < z → z < 1 →
      (∑ i ∈ S, x i*bill (h i) (l i) (u i) (v i) z) ≤ Q)
    (extreme : (∑ i ∈ S, x i*third (h i) (l i)) ≤ Q+500*K) :
    2.48*(∑ i ∈ S, x i) ≤ 1.24*Q+45*K := by
  have avg := sweep S (fun i => stay (u i) (v i)) (fun i => 4*v i)
    (fun i => x i*rate (h i) (l i)) (fun i => x i*boost (h i) (l i)) Q
    (by
      intro i hi
      obtain ⟨_,_,_,_,_,_,_,vn,_⟩ := valid i hi
      exact ⟨le_min zero_le_one (le_max_left ..),min_le_left ..,by linarith⟩)
    (by
      intro z hz h
      simpa only [bill,mul_add,mul_ite,mul_zero] using steps z hz h)
  have f : 2.48*(∑ i ∈ S, x i) ≤
      (∑ i ∈ S, x i*(u i*(1/h i)+v i*(1/l i))) +
      0.15*(∑ i ∈ S, (stay (u i) (v i)*(x i*rate (h i) (l i))+
        max 0 (1-4*v i)*(x i*boost (h i) (l i)))) +
      0.09*(∑ i ∈ S, x i*third (h i) (l i)) := by
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    obtain ⟨xn,lp,o,hp,lo,s,r⟩ := valid i hi
    have j := mul_le_mul_of_nonneg_left (pointwise lp o hp lo s r) xn
    unfold extra at j
    linarith only [j]
  linarith only [f,base,avg,extreme]

lemma restore {D K X Y : ℝ} (k : 0 ≤ K) (trim : X ≤ Y+1334*K)
    (bound : 2.48*Y ≤ 1.24*((1.25*D+418000)*K)+45*K) :
    X ≤ (5/8*D+211000)*K := by linarith only [k,trim,bound]

end
end IM

-- Graph.lean
/- Credit: @GearoidDC. Endpoint tests from @ryansolves. Incidence identity
   adapted from incident_card_succ and Lift.lean. Extremal matching method
   from @chillout222's regular case. -/
namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

def inside (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  (edges G).filter fun e => e.toFinset ⊆ A

lemma memIn {e : Sym2 (Fin n)} :
    e ∈ inside G A ↔ e ∈ edges G ∧ ∀ i ∈ e, i ∈ A := by
  simp [inside,Finset.subset_iff]

lemma pairIn : s(a,b) ∈ inside G A ↔ G.Adj a b ∧ a ∈ A ∧ b ∈ A := by
  simp [memIn,edges,Sym2.mem_iff]

lemma monoIn (h : A ⊆ B) : inside G A ⊆ inside G B := by
  intro e he
  exact memIn.mpr ⟨(memIn.mp he).1,fun i hi => h ((memIn.mp he).2 i hi)⟩

def star (E : Finset (Sym2 (Fin n))) (x : Sym2 (Fin n) → ℝ) (i : Fin n) :=
  ∑ e ∈ E with i ∈ e, x e

lemma starRow (hx : feasible G x) (h : G.Adj a b) :
    star (inside G A) x a + star (inside G A) x b ≤ 1 + x s(a,b) := by
  classical
  have he : s(a,b) ∈ edges G := by simpa [edges] using h
  have row : incidentBlock G s(a,b) = ((edges G).filter fun e => a ∈ e) ∪
      ((edges G).filter fun e => b ∈ e) := by
    ext f
    simp only [incidentBlock,mem_filter,← nonempty_iff_ne_empty,Finset.Nonempty,
      mem_inter,Sym2.mem_toFinset,Sym2.mem_iff,mem_union]
    grind
  have common : ((edges G).filter fun e => a ∈ e) ∩
      ((edges G).filter fun e => b ∈ e) = {s(a,b)} := by
    ext f
    simp only [mem_inter,mem_filter,mem_singleton]
    constructor
    · exact fun g => (Sym2.mem_and_mem_iff h.ne).mp ⟨g.1.2,g.2.2⟩
    · rintro rfl
      exact ⟨⟨he,Sym2.mem_mk_left ..⟩,⟨he,Sym2.mem_mk_right ..⟩⟩
  have sub (i : Fin n) : star (inside G A) x i ≤ star (edges G) x i :=
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset ..))
      (fun e he _ => hx.1 e (mem_filter.mp he).1)
  apply (add_le_add (sub a) (sub b)).trans
  unfold star
  rw [← sum_union_inter,← row,common,sum_singleton]
  exact add_le_add_left (hx.2 _ he) _

lemma starOne (hx : feasible G x) (a : Fin n) : star (inside G A) x a ≤ 1 := by
  unfold star
  by_cases h : ((inside G A).filter fun e => a ∈ e).Nonempty
  · obtain ⟨e,he⟩ := h
    obtain ⟨ha,hb⟩ := mem_filter.mp he
    apply le_trans _ (hx.2 _ (memIn.mp ha).1)
    apply sum_le_sum_of_subset_of_nonneg _ (fun f hf _ => hx.1 f (mem_filter.mp hf).1)
    intro f hf
    exact mem_filter.mpr ⟨(memIn.mp (mem_filter.mp hf).1).1,nonempty_iff_ne_empty.mp
      ⟨a,mem_inter.mpr ⟨Sym2.mem_toFinset.mpr hb,Sym2.mem_toFinset.mpr (mem_filter.mp hf).2⟩⟩⟩
  · rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
    norm_num

lemma atCenter (hx : feasible G x) (a : Fin n)
    (all : ∀ b ∈ B, G.Adj a b) : (∑ b ∈ B, x s(a,b)) ≤ 1 := by
  have sub : B.image (fun b => s(a,b)) ⊆ (inside G univ).filter fun e => a ∈ e := by
    intro e he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨pairIn.mpr ⟨all b hb,mem_univ _,mem_univ _⟩,Sym2.mem_mk_left ..⟩
  rw [← sum_image (f:=x) (g:=fun b => s(a,b)) (by
    intro i _ j _ eq
    simp only [Sym2.eq_iff] at eq
    grind)]
  exact (sum_le_sum_of_subset_of_nonneg sub
    (fun e he _ => hx.1 e (memIn.mp (mem_filter.mp he).1).1)).trans
      (starOne (A:=univ) hx a)

lemma loss (hx : feasible G x) (A B : Finset (Fin n)) :
    (∑ e ∈ inside G A, x e) ≤ (∑ e ∈ inside G (A \ B), x e) +
      ∑ i ∈ B, star (inside G A) x i := by
  classical
  have eq : inside G (A \ B) = (inside G A).filter (fun e => ∀ i ∈ e, i ∉ B) := by
    ext e
    simp only [mem_filter,memIn,mem_sdiff]
    grind
  rw [eq,sum_filter]
  unfold star
  simp_rw [sum_filter]
  rw [sum_comm (s:=B),← sum_add_distrib]
  apply sum_le_sum
  intro e he
  have nn (i : Fin n) (_ : i ∈ B) : 0 ≤ if i ∈ e then x e else 0 := by
    split
    · exact hx.1 _ (memIn.mp he).1
    · exact le_rfl
  split
  · exact le_add_of_nonneg_right (sum_nonneg nn)
  · rename_i h
    push Not at h
    obtain ⟨i,hi,ib⟩ := h
    have j := single_le_sum nn ib
    simpa [hi] using j

end
end IM

-- Cut.lean
namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

variable [DecidableRel G.Adj]

lemma neighborPay (hx : feasible G x) (A : Finset (Fin n)) (a : Fin n) :
    (∑ i ∈ G.neighborFinset a, star (inside G A) x i) ≤
      degreeBound G * (1-star (inside G A) x a) + 1 := by
  have sub (i) (hi : i ∈ G.neighborFinset a) := (G.mem_neighborFinset a i).mp hi
  have deg : (G.degree a : ℝ) ≤ degreeBound G := by
    have eq : degreeBound G = G.maxDegree := by unfold degreeBound; congr 1
    rw [eq]
    exact_mod_cast G.degree_le_maxDegree a
  calc
    _ ≤ ∑ i ∈ G.neighborFinset a, ((1-star (inside G A) x a)+x s(a,i)) := by
      exact sum_le_sum fun i hi => by linarith only [starRow (A:=A) hx (sub i hi)]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,G.card_neighborFinset_eq_degree]
      exact add_le_add (mul_le_mul_of_nonneg_right deg (sub_nonneg.mpr (starOne hx a)))
        (atCenter hx a sub)

lemma cutPay (hx : feasible G x) (A : Finset (Fin n)) (a b : Fin n)
    (big : 11/8 < star (inside G A) x a + star (inside G A) x b) :
    (∑ e ∈ inside G A, x e) ≤
      (∑ e ∈ inside G (A \ (G.neighborFinset a ∪ G.neighborFinset b)), x e)
        + (5/8 * degreeBound G + 2) := by
  apply (loss hx A _).trans
  apply add_le_add le_rfl
  have tot := sum_union_inter (s₁:=G.neighborFinset a) (s₂:=G.neighborFinset b)
    (f:=star (inside G A) x)
  have nn (i : Fin n) : 0 ≤ star (inside G A) x i :=
    sum_nonneg fun e he => hx.1 _ (memIn.mp (mem_filter.mp he).1).1
  have g : 0 ≤ ∑ i ∈ G.neighborFinset a ∩ G.neighborFinset b, star (inside G A) x i :=
    sum_nonneg fun i _ => nn i
  linarith only [tot,g,neighborPay hx A a,neighborPay hx A b,
    mul_le_mul_of_nonneg_left big.le (Nat.cast_nonneg (α:=ℝ) (degreeBound G))]

end
end IM

-- Peel.lean
namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

def capped (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Sym2 (Fin n) → ℝ) :=
  ∀ a ∈ A, ∀ b ∈ A, G.Adj a b → star (inside G A) x a + star (inside G A) x b ≤ 11/8

end
end IM

-- Omit.lean
namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

lemma sparse (hx : feasible G x) {d : ℝ} (a : Fin n) (B : Finset (Fin n))
    (all : ∀ b ∈ B, G.Adj a b ∧ d ≤ x s(a,b)) : B.card * d ≤ (1 : ℝ) := by
  have g : (∑ _b ∈ B, d) ≤ ∑ b ∈ B, x s(a,b) :=
    sum_le_sum fun b hb => (all b hb).2
  rw [sum_const,nsmul_eq_mul] at g
  exact g.trans (atCenter hx a fun b hb => (all b hb).1)

lemma lossCard (hx : feasible G x) (A B : Finset (Fin n)) :
    (∑ e ∈ inside G A, x e) ≤ (∑ e ∈ inside G (A \ B), x e) + B.card := by
  apply (loss hx A B).trans
  apply add_le_add le_rfl
  simpa using sum_le_sum (s:=B) (fun i _ => starOne (A:=A) hx i)

def separated (G : SimpleGraph (Fin n)) (F : Finset (Fin n)) (L : Fin n → ℝ) :=
  ∀ a ∈ F, ∀ b ∈ F, G.Adj a b → L a ≤ 0.50075 ∨ L b ≤ 0.50075

end
end IM

-- Weights.lean
namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

lemma orient (L : Fin n → ℝ) :
    ∃ a b : Sym2 (Fin n) → Fin n, ∀ e, s(a e,b e) = e ∧ L (b e) ≤ L (a e) := by
  have pair (e : Sym2 (Fin n)) : ∃ a b, s(a,b) = e ∧ L b ≤ L a := by
    induction e using Sym2.inductionOn with
    | _ i j =>
      rcases le_total (L i) (L j) with h|h
      · exact ⟨j,i,Sym2.eq_swap,h⟩
      · exact ⟨i,j,rfl,h⟩
  choose a b h using pair
  exact ⟨a,b,h⟩

lemma incidence (G : SimpleGraph (Fin n)) (E : Finset (Sym2 (Fin n)))
    (sub : E ⊆ edges G) (x : Sym2 (Fin n) → ℝ) (p : Fin n → ℝ)
    (a b : Sym2 (Fin n) → Fin n) (eq : ∀ e, s(a e,b e) = e) :
    (∑ e ∈ E, x e * (p (a e)+p (b e))) = ∑ i, star E x i * p i := by
  classical
  unfold star
  simp_rw [sum_filter,sum_mul]
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro e he
  have adj : G.Adj (a e) (b e) := by
    have q : s(a e,b e) ∈ edges G := (eq e).symm ▸ sub he
    simpa [edges] using q
  have mem (i : Fin n) : i ∈ e ↔ i = a e ∨ i = b e := by
    exact (show i ∈ e ↔ i ∈ s(a e,b e) by rw [eq]).trans Sym2.mem_iff
  have s (i : Fin n) : (if i ∈ e then x e else 0)*p i =
      (if i = a e then x e*p (a e) else 0) + (if i = b e then x e*p (b e) else 0) := by
    by_cases h : i = a e
    · simp [mem,h,adj.ne]
    by_cases j : i = b e
    · simp [mem,h,j,adj.ne.symm]
    simp [mem,h,j]
  simp_rw [s,sum_add_distrib]
  simp [mul_add]

def charge (L p : Fin n → ℝ) (i j : Fin n) :=
  p i * (1/L i) + p j * (1/L j)

lemma chargeBound (hx : feasible G x) (A : Finset (Fin n)) (sub : E ⊆ inside G A)
    (a b : Sym2 (Fin n) → Fin n) (eq : ∀ e, s(a e,b e) = e)
    (p : Fin n → ℝ) (nn : ∀ i, 0 ≤ p i) :
    (∑ e ∈ E, x e * charge (star (inside G A) x) p (a e) (b e)) ≤ ∑ i, p i := by
  let L := star (inside G A) x
  have es : E ⊆ edges G := sub.trans (filter_subset ..)
  apply le_trans (incidence G E es x (fun i => p i * (1/L i)) a b eq).le
  apply sum_le_sum
  intro i _
  have g : star E x i ≤ L i := sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ sub) (fun e he _ => hx.1 _ (memIn.mp (mem_filter.mp he).1).1)
  have t : 0 ≤ star E x i := sum_nonneg (fun e he => hx.1 e (es (mem_filter.mp he).1))
  have b := nn i
  rcases (t.trans g).eq_or_lt with k|k
  · simp [← k,b]
  · apply (mul_le_mul_of_nonneg_right g (mul_nonneg b (by positivity : 0 ≤ 1/L i))).trans
    exact le_of_eq (by field_simp)

lemma starPos (hx : feasible G x) {e : Sym2 (Fin n)} (he : e ∈ inside G A)
    (pos : 0 < x e) {i : Fin n} (hi : i ∈ e) : 0 < star (inside G A) x i := by
  apply pos.trans_le
  apply single_le_sum _ (mem_filter.mpr ⟨he,hi⟩)
  intro f hf
  exact hx.1 _ (memIn.mp (mem_filter.mp hf).1).1

def priceOn (G : SimpleGraph (Fin n)) (J : Finset (Fin n)) (L p : Fin n → ℝ) :=
  (∀ i, 0 ≤ p i) ∧ ∀ i ∈ J, ∀ j ∈ J, G.Adj i j → L j ≤ L i →
    rows (L i) (L j) (p i) (p j)

lemma asym {L p : Fin n → ℝ} (pr : priceOn G A L p)
    (ha : a ∈ A) (hb : b ∈ A) (adj : G.Adj a b) : 1.25 ≤ p a + 1.5*p b := by
  rcases le_total (L b) (L a) with g|g
  · exact (pr.2 _ ha _ hb adj g).2.2.1
  · exact (pr.2 _ hb _ ha adj.symm g).2.2.2.1

def budget (G : SimpleGraph (Fin n)) (k : ℕ) :=
  (1.25*(degreeBound G : ℝ)+418000)*k

def free (G : SimpleGraph (Fin n)) (F : Finset (Fin n)) (P : Finset (Sym2 (Fin n))) := by
  classical
  exact F.filter fun i => ∀ e ∈ P, ∀ j ∈ e, ¬ G.Adj i j

lemma memFree {i : Fin n} : i ∈ free G A M ↔ i ∈ A ∧ ∀ e ∈ M, ∀ j ∈ e, ¬ G.Adj i j := by
  classical
  exact mem_filter

end
end IM

-- Cover.lean
namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

def stable (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  ∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j

variable [DecidableRel G.Adj]
def around (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :=
  S.biUnion fun i => G.neighborFinset i

lemma memAround : b ∈ around G A ↔ ∃ i ∈ A, G.Adj i b := by simp [around]

end
end IM

-- Threshold.lean
namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

lemma rateTwo (h l : ℝ) : rate h l ≤ 2 := by
  unfold rate
  split <;> exact min_le_left ..

lemma paid {p h : ℝ} (pos : 0 < h) (lo : h ≤ 0.54) (pr : 1.25 ≤ p) :
    2 ≤ p*(1/h) := by
  rw [← mul_div_assoc,mul_one]
  exact (le_div_iff₀ pos).mpr (by linarith)

lemma highStable {L : Fin n → ℝ} (sep : separated G A L) :
    stable G (A.filter fun i => 0.50075 < L i) := by
  intro i hi j hj adj
  obtain ⟨ia,il⟩ := mem_filter.mp hi
  obtain ⟨ja,jl⟩ := mem_filter.mp hj
  exact (sep i ia j ja adj).elim (not_le.mpr il) (not_le.mpr jl)

end
end IM

-- Snapshot from GearoidDC's im-lean-1812/Extreme.lean
namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

variable [DecidableRel G.Adj]

def hot (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Fin n → ℝ)
    (i : Fin n) (r : ℝ) := (G.neighborFinset i).filter fun j => r < L j

lemma hotSize (hx : feasible G x) {i : Fin n} {r : ℝ} {m : ℕ} (hm : 0 < (m:ℝ))
    (h : 1+1/(m:ℝ) ≤ star (inside G A) x i + r) :
    (hot G (star (inside G A) x) i r).card ≤ m := by
  let L := star (inside G A) x
  have b : (hot G L i r).card * (1/(m:ℝ)) ≤ 1 := by
    apply sparse hx i
    intro j hj
    obtain ⟨ji,z⟩ := mem_filter.mp hj
    have ij := (G.mem_neighborFinset i j).mp ji
    refine ⟨ij,?_⟩
    unfold L at z
    linarith only [starRow (A:=A) hx ij,h,z]
  rw [← mul_div_assoc,mul_one,div_le_iff₀ hm,one_mul] at b
  exact_mod_cast b

end
end IM

-- Private source: xGlobal
-- GearoidDC with Codex. Private Lean integration, retaining original attributions.

-- im-lean-1812/Bins.lean e277cbf7f786bcbffa98cc1fc1a5f5be88267eba2d66d70974438aa58dfd2002
namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

def lowSet (G : SimpleGraph (Fin n)) (F : Finset (Fin n)) (L : Fin n → ℝ) (j : Fin n) :=
  j ∈ F ∧ ∃ i ∈ F, G.Adj i j ∧ 0.50075 < L i ∧ 1.003 < L i+L j

end
end IM

-- im-lean-1812/Exchange.lean fdf643a1169ab57b3e469728319f1ccf7e34f3261bac0ad902cb2679f1cd7820
namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

variable {e f : Sym2 (Fin n)} {N : Finset (Sym2 (Fin n))}

def sees (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) (i : Fin n) :=
  ∃ j ∈ e, G.Adj i j

def cross (G : SimpleGraph (Fin n)) (e f : Sym2 (Fin n)) :=
  ∃ i ∈ e, sees G f i

lemma crossSelf (he : e ∈ edges G) : cross G e e := by
  induction e using Sym2.inductionOn with
  | _ i j =>
    exact ⟨i,Sym2.mem_mk_left ..,j,Sym2.mem_mk_right ..,by simpa [edges] using he⟩

lemma crossFlip (h : cross G e f) : cross G f e := by
  obtain ⟨i,hi,j,hj,adj⟩ := h
  exact ⟨j,hj,i,hi,adj.symm⟩

lemma imCross (im : inducedMatching G M) (he : e ∈ M) (hf : f ∈ M)
    (h : cross G e f) : e = f := by
  obtain ⟨i,hi,j,hj,adj⟩ := h
  exact (induced_iff_endpoints.mp im).2 e he f hf i hi j hj adj

lemma singleIM (he : e ∈ edges G) : inducedMatching G {e} := by
  apply induced_iff_endpoints.mpr
  exact ⟨singleton_subset_iff.mpr he,fun _ h _ j _ _ _ _ _ =>
    (mem_singleton.mp h).trans (mem_singleton.mp j).symm⟩

lemma inFree : e ∈ inside G (free G A M) ↔ e ∈ inside G A ∧ ∀ f ∈ M, ¬ cross G e f := by
  rw [memIn,memIn]
  simp only [memFree,cross,sees]
  grind

lemma joinIM (s : M ⊆ inside G A) (im : inducedMatching G M)
    (t : N ⊆ inside G (free G A M)) (it : inducedMatching G N) :
    M ∪ N ⊆ inside G A ∧ inducedMatching G (M ∪ N) ∧ Disjoint M N := by
  refine ⟨union_subset s (fun _ h => (inFree.mp (t h)).1),?_,?_⟩
  · apply induced_iff_endpoints.mpr
    refine ⟨union_subset im.1 it.1,?_⟩
    intro e he f hf a ha b hb ab
    have h : cross G e f := ⟨a,ha,b,hb,ab⟩
    rcases mem_union.mp he with le|le <;> rcases mem_union.mp hf with lf|lf
    · exact imCross im le lf h
    · exact ((inFree.mp (t lf)).2 _ le (crossFlip h)).elim
    · exact ((inFree.mp (t le)).2 _ lf h).elim
    · exact imCross it le lf h
  · exact disjoint_left.mpr fun e he hn =>
      (inFree.mp (t hn)).2 _ he (crossSelf (im.1 he))

lemma imSub (im : inducedMatching G M) (sub : N ⊆ M) : inducedMatching G N := by
  apply induced_iff_endpoints.mpr
  exact ⟨sub.trans im.1,fun e he f hf => (induced_iff_endpoints.mp im).2 e (sub he) f (sub hf)⟩

def one (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  ∀ M, M ⊆ inside G A → inducedMatching G M → M.card ≤ 1

end
end IM

-- im-lean-1812/Flow.lean 4250325b1bb17fd8e02d9ea67ba65b9c5e812923227433fa686e15039f07c25b
namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

/- Each dual row is kept separately. The totals already include the
   multiplier, so even repeated rows on one edge need no merging. -/
structure Flow (n : ℕ) where
  i : Fin n
  j : Fin n
  u : ℝ
  v : ℝ
  z : ℝ
  f : ℝ

def Flow.atV (r : Flow n) (i : Fin n) :=
  (if i = r.i then r.u else 0) + (if i = r.j then r.v else 0)

def Flow.good (r : Flow n) (G : SimpleGraph (Fin n)) (J : Finset (Fin n)) (L : Fin n → ℝ) :=
  s(r.i,r.j) ∈ inside G J ∧ L r.j ≤ L r.i ∧
  0 ≤ r.z ∧ 0 ≤ r.f ∧ r.z ≤ r.u ∧ r.z + r.f ≤ r.v ∧
  (L r.i + L r.j ≤ 1.003 →
    r.f = 0 ∧ 2.5*r.z ≤ r.u+r.v + 2.5*max 0 (L r.i+L r.j-1)*r.z)

end
end IM

-- im-lean-1812/Cost.lean 8940915bfea27daab5af72b232c93e735d464d16b01c3b1dcc62212b435db4d6
namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

open scoped Classical
variable {R : Type} [Fintype R] {r : R → Flow n} {L : Fin n → ℝ}
    {e f : Sym2 (Fin n)}

def visit (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) (i : Fin n) : ℝ :=
  ∑ j ∈ e.toFinset, if G.Adj i j then (1:ℝ) else 0

def fee (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) (r : Flow n) :=
  (if cross G s(r.i,r.j) e then r.z else 0) + visit G e r.j * r.f

def pay (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) (r : Flow n) :=
  visit G e r.i * r.u + visit G e r.j * (r.v-r.f)

def privateZ (J : Finset (Fin n)) (r : Flow n) :=
  if r.i ∈ J ∧ r.j ∈ J then r.z else 0

lemma visitNN (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) (i : Fin n) :
    0 ≤ visit G e i := sum_nonneg fun _ _ => by split <;> norm_num

lemma visitHit (h : sees G e a) : 1 ≤ visit G e a := by
  obtain ⟨j,hj,adj⟩ := h
  have g : (if G.Adj a j then (1:ℝ) else 0) ≤ visit G e a := by
    apply single_le_sum _ (Sym2.mem_toFinset.mpr hj)
    intro k hk
    split <;> norm_num
  simpa [adj] using g

lemma feeBound {w : Flow n} (g : w.good G A L) (J : Finset (Fin n)) (e : Sym2 (Fin n)) :
    fee G e w - privateZ J w + (if w.i ∈ J ∧ w.j ∈ J then pay G e w else 0) ≤
      visit G e w.i * w.u + visit G e w.j * w.v := by
  obtain ⟨_,_,z,f,u,v,_⟩ := g
  have i := visitNN G e w.i
  have j := visitNN G e w.j
  have ih := mul_nonneg i (z.trans u)
  have jh := mul_le_mul_of_nonneg_left v j
  have zh := mul_nonneg j z
  unfold fee privateZ pay
  by_cases k : w.i ∈ J ∧ w.j ∈ J
  · rw [if_pos k,if_pos k]
    split <;> linarith
  rw [if_neg k,if_neg k]
  split
  · rename_i h
    obtain ⟨a,ha,hit⟩ := h
    rcases Sym2.mem_iff.mp ha with rfl|rfl
    · linarith only [jh,zh,u,mul_le_mul_of_nonneg_right (visitHit hit) (z.trans u)]
    · linarith only [ih,jh,mul_le_mul_of_nonneg_right (visitHit hit) z]
  · linarith only [jh,zh,ih]

lemma capacity (G : SimpleGraph (Fin n))
    (cap : ∀ i, (∑ t, (r t).atV i) ≤ 1) (he : e ∈ edges G) :
    (∑ t, (visit G e (r t).i * (r t).u + visit G e (r t).j * (r t).v)) ≤
      2 * (degreeBound G : ℝ) := by
  have total (i) : (∑ t, (r t).atV i) ≤ 1 := cap i
  have one (j : Fin n) :
      (∑ t, ((if G.Adj (r t).i j then (1:ℝ) else 0) * (r t).u +
        (if G.Adj (r t).j j then (1:ℝ) else 0) * (r t).v)) ≤ degreeBound G := by
    have d : degreeBound G = G.maxDegree := by unfold degreeBound; congr 1
    calc
      _ = ∑ i ∈ G.neighborFinset j, ∑ t, (r t).atV i := by
        rw [sum_comm]
        apply sum_congr rfl
        intro t _
        simp [Flow.atV,sum_add_distrib,SimpleGraph.adj_comm (v:=j),ite_mul]
      _ ≤ ∑ _i ∈ G.neighborFinset j, (1:ℝ) := sum_le_sum fun i _ => total i
      _ ≤ _ := by
        rw [d]
        simpa using (show (G.degree j : ℝ) ≤ G.maxDegree by exact_mod_cast G.degree_le_maxDegree j)
  have g := sum_le_sum (s:=e.toFinset) (fun j _ => one j)
  rw [sum_const,nsmul_eq_mul,Sym2.card_toFinset_of_not_isDiag _
    (G.not_isDiag_of_mem_edgeFinset (by simpa [edges] using he : e ∈ G.edgeFinset)),
    Nat.cast_ofNat,sum_comm] at g
  unfold visit
  simp_rw [sum_mul,← sum_add_distrib]
  exact g

end
end IM

-- im-lean-1812/Counting.lean a3b59cd131f62441f21b6c96c02bfdad44db88ceb9a252066656454cbecc1ca6
namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

open scoped Classical
variable {R : Type} [Fintype R] {r : R → Flow n} {L : Fin n → ℝ}
    {e f : Sym2 (Fin n)}

def missed (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (M : Finset (Sym2 (Fin n)))
    (L : Fin n → ℝ) :=
  (free G A M).filter (lowSet G A L)

end
end IM

-- im-lean-1812/Local.lean 7b733509bda907b68c775de6a72a44c09b78fa686cc6402e4e035f6793e658a5
namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

open scoped Classical
variable {R : Type} [Fintype R] {r : R → Flow n} {L : Fin n → ℝ}
    {e f : Sym2 (Fin n)}

def LocalWitness (G : SimpleGraph (Fin n)) (x : Sym2 (Fin n) → ℝ) : Prop :=
    feasible G x → ∀ A J, J ⊆ A → separated G J (star (inside G A) x) →
    one G J → (inside G J).Nonempty →
    ∀ {R : Type} (T : Finset R) (r : R → Flow n),
      (∀ t ∈ T, (r t).good G J (star (inside G A) x)) →
      (∀ i, (∑ t ∈ T, (r t).atV i) ≤ 1) →
      ∃ e ∈ inside G J, 2 * (∑ t ∈ T, (r t).z) ≤ (∑ t ∈ T, pay G e (r t)) + 445656

end
end IM

/- GearoidDC / Codex. H3 incident-block stage. The graph codec and list
   combinators come from the parallel H3Test pilot (PolyTimeLib credits
   in Poly.lean). This file imports no theorem of H2. -/
namespace Extract
open H3Test H3Bits IMCounter

open OMA.S_arxiv_1812_05930 Finset
variable {X Y : Type}
lemma firstMem (d : Y) (l : List Y) (a : Y) (ha : a ∈ l) : l[0]?.getD d ∈ l := by
  cases l with
  | nil => simp at ha
  | cons => simp

theorem topSpec (d : Y) (l : List Y) (w : Y → ℕ) (a : Y) (ha : a ∈ l) :
    top d l w ∈ l ∧ ∀ j ∈ l, w j ≤ w (top d l w) := by
  classical
  obtain ⟨b,hb,gt⟩ := l.toFinset.exists_max_image w ⟨a,List.mem_toFinset.mpr ha⟩
  let p := fun c => !(l.any fun k => decide (w c + 1 ≤ w k))
  have ok : b ∈ l.filter p := by
    refine List.mem_filter.mpr ⟨List.mem_toFinset.mp hb,?_⟩
    simp only [p,Bool.not_eq_true',List.any_eq_false,decide_eq_true_eq]
    exact fun j hj => Nat.not_lt.mpr (gt j (List.mem_toFinset.mpr hj))
  obtain ⟨mem,h⟩ := List.mem_filter.mp (firstMem d _ _ ok)
  refine ⟨mem,?_⟩
  simp only [p,Bool.not_eq_true',List.any_eq_false,decide_eq_true_eq] at h
  exact fun j hj => Nat.le_of_not_gt (h j hj)

lemma filterFlat (l : List Y) (p : Y → Bool) :
    l.filter p = l.flatMap (fun i => if p i then [i] else []) := by
  induction l with
  | nil => rfl
  | cons a t ih => cases h : p a <;> simp [h,ih]
lemma nodupV (x : Bits) : (vertices x).Nodup := by
  have h (l : List ℕ) (m : ℕ) : (l.flatMap fun i => if decide (i+1 ≤ m) then [i] else []) =
      l.filter fun i => decide (i+1 ≤ m) := (filterFlat ..).symm
  unfold vertices vertsUpTo
  rw [h]
  exact List.nodup_range.filter _

lemma nodupMenu (x : Bits) : (menu x).Nodup :=
  List.Nodup.filter _ ((nodupV x).product (nodupV x))

end Extract
/- GearoidDC / Codex. Both orientations are sampled, then combined on Sym2.
   No oracle or optimum is computed. All matrix positions are retained. -/
namespace Extract
open H3Test H3Bits IMCounter

open OMA.S_arxiv_1812_05930 Finset
variable {n : ℕ} {G : SimpleGraph (Fin n)} {M : Finset (Sym2 (Fin n))}
  {p : Arc} {e : Sym2 (Fin n)}

lemma menu_iff : p ∈ menu (graphBits G) ↔ ∃ i j : Fin n, p = code i j ∧ G.Adj i j := by
  constructor
  · intro h
    obtain ⟨hp,u⟩ := List.mem_filter.mp h
    obtain ⟨i,j,rfl⟩ := memPairs.mp hp
    exact ⟨i,j,rfl,(entry_eq G i j).mp u⟩
  · rintro ⟨i,j,rfl,adj⟩
    exact List.mem_filter.mpr ⟨memPairs.mpr ⟨i,j,rfl⟩,(entry_eq G i j).mpr adj⟩

lemma menu_le (G : SimpleGraph (Fin n)) :
    (menu (graphBits G)).toFinset.card ≤ (graphBits G).length := by
  apply (List.toFinset_card_le _).trans
  apply (List.length_filter_le _ _).trans
  rw [pairs_eq,graphLength]
  simp [List.length_flatMap,List.map_const',List.sum_replicate]

lemma reps (e : Sym2 (Fin n)) : ∃ t : Fin n × Fin n, e = s(t.1,t.2) := by
  induction e using Sym2.inductionOn with
  | _ i j => exact ⟨(i,j),rfl⟩

noncomputable def enc (e : Sym2 (Fin n)) : Arc :=
  code (reps e).choose.1 (reps e).choose.2

lemma rep (e : Sym2 (Fin n)) : ∃ i j : Fin n, enc e = code i j ∧ e = s(i,j) :=
  ⟨_,_,rfl,(reps e).choose_spec⟩

lemma encMenu (he : e ∈ edges G) : enc e ∈ menu (graphBits G) := by
  obtain ⟨i,j,u,v⟩ := rep e
  exact menu_iff.mpr ⟨i,j,u,by simpa [edges,v] using he⟩

lemma encInj : Function.Injective (enc (n:=n)) := by
  intro e f eq
  obtain ⟨i,j,u,v⟩ := rep e
  obtain ⟨a,b,w,z⟩ := rep f
  rw [u,w] at eq
  have g : i = a := Fin.ext (congrArg Prod.fst eq)
  have h : j = b := Fin.ext (congrArg Prod.snd eq)
  rw [v,z,g,h]

lemma countBound (im : inducedMatching G M) : M.card ≤ (graphBits G).length := by
  rw [← card_image_of_injective M encInj]
  apply le_trans _ (menu_le G)
  apply card_le_card
  intro p hp
  obtain ⟨e,he,rfl⟩ := mem_image.mp hp
  exact List.mem_toFinset.mpr (encMenu (im.1 he))

lemma touchBlock (i j a b : Fin n) (h : G.Adj a b) :
    touch (code i j) (code a b) = true ↔ s(a,b) ∈ incidentBlock G s(i,j) := by
  have he : s(a,b) ∈ edges G := by simpa [edges] using h
  simp only [incidentBlock,mem_filter,he,true_and,← nonempty_iff_ne_empty,Finset.Nonempty,
    mem_inter,Sym2.mem_toFinset,Sym2.mem_iff,touch,code,Bool.or_eq_true,decide_eq_true_eq,
    ← Fin.ext_iff]
  constructor
  · rintro ((u|u)|(u|u))
    · exact ⟨i,.inl rfl,.inl u⟩
    · exact ⟨i,.inl rfl,.inr u⟩
    · exact ⟨j,.inr rfl,.inl u⟩
    · exact ⟨j,.inr rfl,.inr u⟩
  · rintro ⟨k,hk,hk'⟩
    rcases hk with rfl|rfl <;> tauto

lemma capRow (im : inducedMatching G M) (hp : p ∈ menu (graphBits G)) :
    (∑ e ∈ M, block M.card p (enc e)) ≤ M.card := by
  obtain ⟨i,j,rfl,adj⟩ := menu_iff.mp hp
  let B := incidentBlock G s(i,j)
  have le : (M ∩ B).card ≤ 1 := by
    rw [inter_comm]
    exact im.2 _ (by simpa [edges] using adj)
  calc
    _ = ∑ e ∈ M, if e ∈ B then M.card else 0 := by
      apply sum_congr rfl
      intro e he
      obtain ⟨a,b,u,v⟩ := rep e
      have g : G.Adj a b := by simpa [v,edges] using im.1 he
      rw [u,v]
      simp only [block,B,touchBlock _ _ _ _ g]
    _ = (M ∩ B).card * M.card := by
      rw [← sum_filter]
      simp [filter_mem_eq_inter]
    _ ≤ _ := by simpa using Nat.mul_le_mul_right M.card le

lemma trialFacts (G : SimpleGraph (Fin n)) (q : ℕ) (hq : q ≤ (graphBits G).length) :
    let x := graphBits G
    let l := trial x q
    (∀ c ∈ l, c ∈ menu x) ∧ l.length ≤ (ticks 5 x).length ∧
    (if l.length = (ticks 5 x).length then
      ∀ p ∈ (menu x).toFinset, total (block q) l p ≤ denom x
     else ∀ c ∈ menu x, score (menu x).toFinset unitRow (debt (block q) unitRow l) c <
        score (menu x).toFinset (block q) (debt (block q) unitRow l) c) := by
  let x := graphBits G
  let L := x.length + 1
  have bd (c) (_ : c ∈ menu x) (p) (_ : p ∈ (menu x).toFinset) :
      block q p c ≤ L ∧ unitRow p c ≤ L := by
    unfold L block unitRow
    split <;> exact ⟨by unfold x; omega,by omega⟩
  have en : (ticks 5 x).length * ((menu x).toFinset.card * L^2) ≤ (L^4)^2 := by
    rw [ticksLength]
    apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ((menu_le G).trans (Nat.le_succ _))))
    change L^5 * (L * L^2) ≤ (L^4)^2
    exact le_of_eq (by ring)
  obtain ⟨mem,sz,_,cert⟩ := historyCertificate bd (ticks 5 x) (L^4) en
  change (if (trial x q).length = (ticks 5 x).length then _ else _) at cert
  refine ⟨mem,sz,?_⟩
  change (if (trial x q).length = (ticks 5 x).length then _ else _)
  split
  · rename_i h
    rw [if_pos h] at cert
    intro p hp
    have g : total unitRow (trial x q) p = (ticks 5 x).length := by
      change ((trial x q).map (fun _ => (1:ℕ))).sum = _
      rw [List.map_const',List.sum_replicate,h]
      simp
    have t := cert p hp
    change total (block q) (trial x q) p ≤ total unitRow (trial x q) p + L^4 at t
    rw [g,ticksLength] at t
    exact t
  · rename_i h
    rw [if_neg h] at cert
    exact cert

theorem succeeds (im : inducedMatching G M) (ne : M.Nonempty) : goodQ (graphBits G) M.card = true := by
  let x := graphBits G
  apply decide_eq_true
  by_contra fail
  have cert := (trialFacts G M.card (countBound im)).2.2
  rw [if_neg fail] at cert
  let d := debt (block M.card) unitRow (trial x M.card)
  have bad : (∑ e ∈ M, score (menu x).toFinset unitRow d (enc e)) <
      ∑ e ∈ M, score (menu x).toFinset (block M.card) d (enc e) :=
    sum_lt_sum_of_nonempty ne fun e he => cert _ (encMenu (im.1 he))
  unfold score at bad
  rw [sum_comm,sum_comm (s:=M)] at bad
  apply (not_le_of_gt bad)
  apply sum_le_sum
  intro p hp
  rw [← mul_sum]
  simp only [unitRow,mul_one,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm M.card]
  exact Nat.mul_le_mul_left _ (capRow im (List.mem_toFinset.mp hp))

end Extract

/- GearoidDC / Codex. Specializations and adaptations from the private
   211000 IM proof (im-lean-1812 and induced-matching-h2-private).
   Credits @ryansolves, @chillout222 and the H2 integration team.
   No changes to the H2 sources. -/
namespace Extract
open IM Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

open scoped Classical
variable {R : Type} [Fintype R] {r : R → Flow n} {L : Fin n → ℝ} {e : Sym2 (Fin n)}
def Blocks (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (M : Finset (Sym2 (Fin n))) :=
  ∀ e ∈ inside G A, ∃ f ∈ M, cross G e f

lemma stableFree (hm : Blocks G A M) : stable G (free G A M) := by
  intro i hi j hj adj
  obtain ⟨ia,fi⟩ := memFree.mp hi
  obtain ⟨ja,fj⟩ := memFree.mp hj
  obtain ⟨e,he,k,hk,v,hv,g⟩ := hm _ (pairIn.mpr ⟨adj,ia,ja⟩)
  rcases Sym2.mem_iff.mp hk with rfl|rfl
  · exact fi e he v hv g
  · exact fj e he v hv g

lemma localcountZ (hm : Blocks G A M) {w : Flow n} (g : w.good G A L) :
    2*w.z ≤ ∑ e ∈ M, ((if cross G s(w.i,w.j) e then w.z else 0) +
      privateZ (free G A (M.erase e)) w) := by
  let c (e) := (if cross G s(w.i,w.j) e then w.z else 0) +
      privateZ (free G A (M.erase e)) w
  have z := g.2.2.1
  have nn (e) (_ : e ∈ M) : 0 ≤ c e := by
    unfold c privateZ
    split_ifs <;> linarith
  have pos (e) (h : cross G s(w.i,w.j) e) : w.z ≤ c e := by
    unfold c privateZ
    rw [if_pos h]
    split <;> linarith
  obtain ⟨e,he,h⟩ := hm _ g.1
  by_cases u : ∀ f ∈ M.erase e, ¬ cross G s(w.i,w.j) f
  · have j := pairIn.mp (inFree.mpr ⟨g.1,u⟩)
    have k := single_le_sum nn he
    have eq : c e = w.z + w.z := by
      unfold c privateZ
      rw [if_pos h,if_pos j.2]
    exact (by linarith only [eq] : 2*w.z ≤ c e).trans k
  · push Not at u
    obtain ⟨f,hf,v⟩ := u
    have k := single_le_sum (s:=M.erase e) (f:=c)
      (fun i hi => nn i (mem_erase.mp hi).2) hf
    change 2*w.z ≤ ∑ e ∈ M, c e
    linarith only [k,pos f v,pos e h,sum_erase_add M c he]

lemma localcountF (_hm : Blocks G A M)
    {w : Flow n} (g : w.good G A L) :
    w.f ≤ (∑ e ∈ M, visit G e w.j*w.f) + ∑ i ∈ missed G A M L, w.atV i := by
  have h := g.2.2
  have nn (i) : 0 ≤ w.atV i := by
    unfold Flow.atV
    split_ifs <;> linarith [h.1,h.2.1,h.2.2.1,h.2.2.2.1]
  have np (e) (_ : e ∈ M) := mul_nonneg (visitNN G e w.j) h.2.1
  by_cases hit : ∃ e ∈ M, sees G e w.j
  · obtain ⟨e,he,u⟩ := hit
    have j := single_le_sum np he
    exact (show w.f ≤ visit G e w.j*w.f by
      linarith only [mul_le_mul_of_nonneg_right (visitHit u) h.2.1]).trans
        (j.trans (le_add_of_nonneg_right (sum_nonneg fun i _ => nn i)))
  have off : ∀ e ∈ M, ∀ i ∈ e, ¬ G.Adj w.j i := by
    intro e he i hi a
    exact hit ⟨e,he,i,hi,a⟩
  apply le_trans _ (le_add_of_nonneg_left (sum_nonneg np))
  by_cases big : 1.003 < L w.i + L w.j
  · obtain ⟨ij,ia,ja⟩ := pairIn.mp g.1
    have high : 0.50075 < L w.i := by linarith only [big,g.2.1]
    have m : w.j ∈ missed G A M L :=
      mem_filter.mpr ⟨memFree.mpr ⟨ja,off⟩,ja,w.i,ia,ij,high,big⟩
    apply le_trans _ (single_le_sum (fun i _ => nn i) m)
    unfold Flow.atV
    rw [if_pos rfl]
    split <;> linarith [h.1,h.2.2.1,h.2.2.2.1]
  · rw [(h.2.2.2.2 (le_of_not_gt big)).1]
    exact sum_nonneg fun i _ => nn i

lemma localcount (hm : Blocks G A M)
    (good : ∀ t, (r t).good G A L) (cap : ∀ i, (∑ t, (r t).atV i) ≤ 1) :
    (∑ t, (2*(r t).z+(r t).f)) ≤
      (∑ e ∈ M, ((∑ t, fee G e (r t)) +
        ∑ t, privateZ (free G A (M.erase e)) (r t))) + (missed G A M L).card := by
  let B := missed G A M L
  have b : (∑ i ∈ B, ∑ t, (r t).atV i) ≤ (B.card : ℝ) := by
    simpa using sum_le_sum (s:=B) (fun i _ => cap i)
  apply le_trans _ (add_le_add le_rfl b)
  simp_rw [← sum_add_distrib]
  rw [sum_comm (s:=M),sum_comm (s:=B),← sum_add_distrib]
  apply sum_le_sum
  intro t _
  have f := localcountF hm (good t)
  have z := localcountZ hm (good t)
  unfold fee
  simp_rw [sum_add_distrib] at z ⊢
  unfold B
  linarith only [f,z]

lemma cheapLocal (wit : LocalWitness G x) (hx : feasible G x) (A : Finset (Fin n)) (sub : B ⊆ A)
    (sep : separated G B (star (inside G A) x))
    (sb : M ⊆ inside G B) (im : inducedMatching G M)
    (oneP : ∀ e ∈ M, one G (free G B (M.erase e))) (he : e ∈ M)
    (good : ∀ t, (r t).good G B (star (inside G A) x))
    (cap : ∀ i, (∑ t, (r t).atV i) ≤ 1)
    (least : ∀ f ∈ inside G (free G B (M.erase e)),
      (∑ t, fee G e (r t)) ≤ ∑ t, fee G f (r t)) :
    (∑ t, fee G e (r t)) + (∑ t, privateZ (free G B (M.erase e)) (r t)) ≤
      2 * (degreeBound G : ℝ) + 445656 := by
  let J := free G B (M.erase e)
  let T := univ.filter fun t => (r t).i ∈ J ∧ (r t).j ∈ J
  have js : J ⊆ B := fun i hi => (memFree.mp hi).1
  have g : ∀ t ∈ T, (r t).good G J (star (inside G A) x) := by
    intro t ht
    exact ⟨pairIn.mpr ⟨(pairIn.mp (good t).1).1,(mem_filter.mp ht).2⟩,(good t).2⟩
  have fit (i) : (∑ t ∈ T, (r t).atV i) ≤ 1 := by
    apply le_trans _ (cap i)
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro t _ _
    obtain ⟨_,_,a,b,c,d,_⟩ := good t
    unfold Flow.atV
    split_ifs <;> linarith
  obtain ⟨f,hf,w⟩ := wit hx A J (js.trans sub) (fun i hi j hj => sep i (js hi) j (js hj))
    (oneP e he) ⟨e,inFree.mpr ⟨sb he,fun f hf c => (mem_erase.mp hf).1
      (imCross im he (mem_erase.mp hf).2 c).symm⟩⟩ T r g fit
  have b := (sum_le_sum (s:=univ) (fun t _ => feeBound (good t) J f)).trans
    (capacity G cap (memIn.mp hf).1)
  have m := least f hf
  unfold T at w
  rw [sum_filter,sum_filter] at w
  rw [sum_add_distrib,sum_sub_distrib] at b
  change (∑ t, fee G e (r t)) + (∑ t, privateZ J (r t)) ≤ _
  unfold privateZ at b ⊢
  linarith only [m,b,w]

theorem terminalBound (wit : LocalWitness G x) (hx : feasible G x) (A : Finset (Fin n)) (sub : B ⊆ A)
    (sep : separated G B (star (inside G A) x))
    (sb : M ⊆ inside G B) (im : inducedMatching G M)
    (bl : Blocks G B M) (oneP : ∀ e ∈ M, one G (free G B (M.erase e)))
    (good : ∀ t, (r t).good G B (star (inside G A) x))
    (fit : ∀ i, (∑ t, (r t).atV i) ≤ 1)
    (least : ∀ e ∈ M, ∀ f ∈ inside G (free G B (M.erase e)),
      (∑ t, fee G e (r t)) ≤ ∑ t, fee G f (r t))
    {k : ℕ} (size : M.card ≤ k)
    (few : (missed G B M (star (inside G A) x)).card ≤ 222778*k) :
    (5/8:ℝ)*(∑ t, (2*(r t).z+(r t).f)) ≤ (1.25*degreeBound G + 418000)*k := by
  have b := sum_le_sum (s:=M) (fun e he =>
    cheapLocal wit hx A sub sep sb im oneP he good fit (least e he))
  rw [sum_const,nsmul_eq_mul] at b
  have u := localcount bl good fit
  have c : ((missed G B M (star (inside G A) x)).card : ℝ) ≤ 222778*k := by
    exact_mod_cast few
  have le : (M.card : ℝ) ≤ k := by exact_mod_cast size
  have d := mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α:=ℝ) (degreeBound G))
  linarith only [b,u,c,le,d,Nat.cast_nonneg (α:=ℝ) k]

end
end Extract

/- Deterministic first admissible local move. The cost function is fixed
   throughout each search. Derived from the transfer and H3Test.Local.
   GearoidDC / Codex, with the endpoint characterization of @ryansolves. -/
namespace Extract
open H3Test H3Bits IMCounter

open OMA.S_arxiv_1812_05930 Finset
open OMA.R_arxiv_1812_05930_R1
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)}
  {M N : Finset (Sym2 (Fin n))} {l U : Chosen} {i j : Fin n}

lemma representUnique (a : Rep l M) (b : Rep l N) : M = N := by
  have sub {P Q : Finset (Sym2 (Fin n))} (p : Rep l P) (q : Rep l Q) : P ⊆ Q := by
    intro e he
    obtain ⟨i,j,rfl,h⟩ := p.2 e he
    obtain ⟨a,b,u,g⟩ := q.1 _ h
    have ia : i = a := Fin.ext (congrArg Prod.fst u)
    have jb : j = b := Fin.ext (congrArg Prod.snd u)
    rw [ia,jb]
    exact g
  exact Subset.antisymm (sub a b) (sub b a)

lemma dropRep (h : Rep l M) (i j : Fin n) :
    Rep (dropEdge l (code i j)) (M.erase s(i,j)) := by
  constructor
  · intro p hp
    obtain ⟨m,t⟩ := List.mem_filter.mp hp
    obtain ⟨a,b,rfl,g⟩ := h.1 _ m
    refine ⟨a,b,rfl,mem_erase.mpr ⟨fun eq => ?_,g⟩⟩
    simp [(same_eq i j a b).mpr eq.symm] at t
  · intro e he
    obtain ⟨neq,m⟩ := mem_erase.mp he
    obtain ⟨a,b,rfl,g⟩ := h.2 _ m
    refine ⟨a,b,rfl,List.mem_filter.mpr ⟨g,?_⟩⟩
    have no : ¬ same (code i j) (code a b) = true := fun h => neq ((same_eq ..).mp h).symm
    cases t : same (code i j) (code a b)
    · rfl
    · exact (no t).elim

lemma available (h : Rep l M) (u : Rep U (IM.inside G A)) :
    Rep (avail (graphBits G) U l) (IM.inside G (IM.free G A M)) := by
  constructor
  · intro p hp
    obtain ⟨m,t⟩ := List.mem_filter.mp hp
    obtain ⟨a,b,rfl,g⟩ := u.1 _ m
    refine ⟨a,b,rfl,IM.inFree.mpr ⟨g,?_⟩⟩
    intro e he cr
    have bad := (H3Test.blocked h a b).mpr ⟨e,he,cr⟩
    simp [bad] at t
  · intro e he
    obtain ⟨g,free⟩ := IM.inFree.mp he
    obtain ⟨a,b,rfl,m⟩ := u.2 _ g
    refine ⟨a,b,rfl,List.mem_filter.mpr ⟨m,?_⟩⟩
    have ng : ¬ covered G M s(a,b) := by
      rintro ⟨f,hf,cr⟩
      exact free f hf cr
    have no : ¬ l.any (clash (graphBits G) (code a b)) = true := fun t => ng ((H3Test.blocked h a b).mp t)
    cases t : l.any (clash (graphBits G) (code a b))
    · rfl
    · exact (no t).elim

def Valid (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (M : Finset (Sym2 (Fin n))) :=
  M ⊆ IM.inside G A ∧ inducedMatching G M

lemma added (v : Valid G A M) (e : Sym2 (Fin n))
    (fresh : e ∈ IM.inside G (IM.free G A M)) :
    Valid G A (insert e M) ∧ e ∉ M := by
  obtain ⟨mem,no⟩ := IM.inFree.mp fresh
  refine ⟨⟨insert_subset mem v.1,?_⟩,fun h => no e h (IM.crossSelf (v.2.1 h))⟩
  apply induced_iff_endpoints.mpr
  refine ⟨insert_subset (IM.memIn.mp mem).1 v.2.1,?_⟩
  intro f hf g hg a ha b hb ab
  rcases mem_insert.mp hf with rfl|mf <;> rcases mem_insert.mp hg with rfl|mg
  · rfl
  · exact (no g mg ⟨a,ha,b,hb,ab⟩).elim
  · exact (no f mf ⟨b,hb,a,ha,ab.symm⟩).elim
  · exact (induced_iff_endpoints.mp v.2).2 _ mf _ mg _ ha _ hb ab

lemma addStep (h : Rep l M) (u : Rep U (IM.inside G A)) (v : Valid G A M)
    {t : Chosen} (ht : t ∈ adds (graphBits G) U l) :
    ∃ P, Rep t P ∧ Valid G A P ∧ P.card = M.card+1 := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
  obtain ⟨a,b,rfl,g⟩ := (available h u).1 _ hp
  obtain ⟨ok,out⟩ := added v _ g
  exact ⟨_,repCons h a b,ok,card_insert_of_notMem out⟩

variable {c : Arc → ℕ} {w : Sym2 (Fin n) → ℚ}

def Costs (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (c : Arc → ℕ)
    (w : Sym2 (Fin n) → ℚ) : Prop :=
  ∀ i j, s(i,j) ∈ IM.inside G A → (c (code i j) : ℚ) = w s(i,j)

lemma improves (h : Rep l M) (u : Rep U (IM.inside G A)) (v : Valid G A M)
    (cost : Costs G A c w) {t : Chosen} (ht : t ∈ options (graphBits G) U l c) :
    ∃ P, Rep t P ∧ Valid G A P ∧ Improves (IM.inside G A) w M P := by
  rcases List.mem_append.mp ht with g|g
  · obtain ⟨P,r,ok,eq⟩ := addStep h u v g
    exact ⟨P,r,ok,.inl (by omega)⟩
  obtain ⟨e,he,it⟩ := List.mem_flatMap.mp g
  obtain ⟨i,j,rfl,ej⟩ := h.1 _ he
  let D := M.erase s(i,j)
  have dv : Valid G A D := ⟨(erase_subset ..).trans v.1, IM.imSub v.2 (erase_subset ..)⟩
  obtain ⟨f,hf,alt⟩ := List.mem_flatMap.mp it
  have dr := dropRep h i j
  obtain ⟨a,b,rfl,ab⟩ := (available dr u).1 _ hf
  obtain ⟨ok,out⟩ := added dv _ ab
  have eq : (insert s(a,b) D).card = M.card := (card_insert_of_notMem out).trans (card_erase_add_one ej)
  rcases List.mem_append.mp alt with t1|t2
  · obtain ⟨P,r,vp,hp⟩ := addStep (repCons dr a b) u ok t1
    exact ⟨P,r,vp,.inl (by rw [hp,eq]; omega)⟩
  have mem := (IM.inFree.mp ab).1
  split at t2
  · rename_i less
    have le : c (code a b) < c (code i j) := of_decide_eq_true less
    have lt : w s(a,b) < w s(i,j) := by
      rw [← cost _ _ mem,← cost _ _ (v.1 ej)]
      exact_mod_cast le
    have fresh : s(a,b) ∉ M := fun m => out (mem_erase.mpr ⟨fun eq => (ne_of_lt lt) (congrArg w eq),m⟩)
    obtain rfl := List.mem_singleton.mp t2
    exact ⟨_,repCons dr a b,ok,.inr ⟨_,ej,_,mem,fresh,lt,rfl⟩⟩
  · simp at t2

end Extract

/- GearoidDC / Codex. Validate and saturate candidate lists. The construction
   preserves each induced candidate and is safe even on arbitrary lists. -/
namespace Extract
open H3Test H3Bits IMCounter

open OMA.S_arxiv_1812_05930 Finset
variable {n : ℕ} {G : SimpleGraph (Fin n)} {M N : Finset (Sym2 (Fin n))}
  {s t : Chosen} {i j : Fin n}

theorem matrixExact (r : Rep s M) :
    matrix (graphBits G) s = matchingBits M := by
  unfold matrix matchingBits matrixBits
  rw [pairs_eq,List.map_flatMap]
  apply List.flatMap_congr
  intro i hi
  rw [List.map_map]
  apply List.map_congr_left
  intro j hj
  exact H3Test.emit r i j

lemma runCount (l : Chosen) (valid : ∀ p ∈ l, ∃ i j : Fin n, p = code i j)
    (r : Rep s M) (im : inducedMatching G M) (sz : s.length = M.card) :
    ∃ P : Finset (Sym2 (Fin n)), Rep (l.foldl (scan (graphBits G)) s) P ∧
      (l.foldl (scan (graphBits G)) s).length = P.card := by
  induction l generalizing s M with
  | nil => exact ⟨_,r,sz⟩
  | cons p l ih =>
    obtain ⟨a,b,rfl⟩ := valid p List.mem_cons_self
    have tail := fun j hj => valid j (List.mem_cons_of_mem _ hj)
    rw [List.foldl_cons,scan]
    split
    · rename_i h
      have adj := (entry_eq G a b).mp (Bool.and_eq_true _ _ |>.mp h).1
      have fresh : ¬covered G M s(a,b) := by
        intro u
        have g := (H3Test.blocked r a b).mpr u
        simp [g] at h
      have absent : s(a,b) ∉ M := fun he => fresh ⟨_,he,IM.crossSelf (im.1 he)⟩
      exact ih tail (repCons r a b) (safeInsert im adj fresh)
        (by rw [List.length_cons,sz,card_insert_of_notMem absent])
    · exact ih tail r im sz

lemma exactSet (r : Rep t M) (im : inducedMatching G M) :
    Rep (greedy (graphBits G) (front (graphBits G) t)) M := by
  let L := front (graphBits G) t
  have all (p) (hp : p ∈ L) : ∃ i j : Fin n, p = code i j ∧ s(i,j) ∈ M := by
    obtain ⟨a,b⟩ := List.mem_filter.mp hp
    obtain ⟨i,j,rfl⟩ := memPairs.mp a
    exact ⟨i,j,rfl,of_decide_eq_true ((H3Test.emit r i j).symm.trans b)⟩
  have sub (l : Chosen) (hl : ∀ p ∈ l, p ∈ L) (s : Chosen)
      (hs : ∀ p ∈ s, p ∈ L) :
      ∀ p ∈ l.foldl (scan (graphBits G)) s, p ∈ L := by
    induction l generalizing s with
    | nil => exact hs
    | cons p l ih =>
      rw [List.foldl_cons]
      apply ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      unfold scan
      split
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|g
        · exact hl _ List.mem_cons_self
        · exact hs _ g
      · exact hs
  obtain ⟨P,rp,_,_,block⟩ := runSpec (G:=G) L (fun j hj => by
    obtain ⟨a,b,h,_⟩ := all j hj
    exact ⟨a,b,h⟩) (M:=∅) (s:=[]) (by simp [H3Test.Rep]) (by simp [inducedMatching])
  have pm : P ⊆ M := by
    intro e he
    obtain ⟨a,b,rfl,g⟩ := rp.2 _ he
    obtain ⟨a',b',eq,mem⟩ := all _ (sub L (fun _ z => z) [] (by simp) _ g)
    have ha : a = a' := Fin.ext (congrArg Prod.fst eq)
    have hb : b = b' := Fin.ext (congrArg Prod.snd eq)
    exact ha.symm ▸ hb.symm ▸ mem
  have eq : M = P := by
    apply Subset.antisymm _ pm
    intro e he
    obtain ⟨a,b,rfl,_⟩ := r.2 _ he
    have g : code a b ∈ L := List.mem_filter.mpr ⟨memPairs.mpr ⟨a,b,rfl⟩,
      (H3Test.emit r a b).trans (decide_eq_true he)⟩
    obtain ⟨f,hf,cr⟩ := block a b g (by simpa [edges] using im.1 he)
    exact (IM.imCross im he (pm hf) cr).symm ▸ hf
  rw [eq]
  exact rp

theorem finishSpec (G : SimpleGraph (Fin n)) (l : Chosen) :
    ∃ M, MaximalIM G M ∧ Rep (finish (graphBits G) l) M ∧
      (finish (graphBits G) l).length = M.card ∧
      ∀ N, Rep l N → inducedMatching G N → N ⊆ M := by
  let x := graphBits G
  let L := front x l ++ pairs x
  have val (p) (hp : p ∈ L) : ∃ i j : Fin n, p = code i j := by
    apply (memPairs (G:=G)).mp
    rcases List.mem_append.mp hp with g|g
    · exact (List.mem_filter.mp g).1
    · exact g
  have init : Rep [] (∅ : Finset (Sym2 (Fin n))) := by simp [H3Test.Rep]
  have ok : inducedMatching G ∅ := by simp [inducedMatching]
  obtain ⟨M,rm,im,_,bl⟩ := runSpec L val init ok
  obtain ⟨P,rp,sz⟩ := runCount L val init ok (by simp)
  have eq := representUnique rp rm
  refine ⟨M,⟨im,?_⟩,rm,sz.trans (congrArg Finset.card eq),?_⟩
  · intro e he
    induction e using Sym2.inductionOn with
    | _ i j =>
      exact bl i j (List.mem_append.mpr (.inr (memPairs.mpr ⟨i,j,rfl⟩)))
        (by simpa [edges] using he)
  · intro N rn good
    obtain ⟨W,rw,_,sub,_⟩ := runSpec (pairs x) (G:=G) (fun _ h => memPairs.mp h)
      (exactSet rn good) good
    have t : Rep (finish x l) W := by
      unfold finish greedy
      rw [List.foldl_append]
      exact rw
    exact (representUnique t rm) ▸ sub

theorem poolSpec (G : SimpleGraph (Fin n)) (pool : List Chosen) :
    ∃ M, MaximalIM G M ∧ emitPool (graphBits G) pool = matchingBits M ∧
      ∀ t ∈ pool, ∀ N, Rep t N → inducedMatching G N → N.card ≤ M.card := by
  let x := graphBits G
  let f := finish x
  obtain ⟨m,h⟩ := topSpec [] (([]::pool).map f) List.length (f [])
    (List.mem_map.mpr ⟨_,List.mem_cons_self,rfl⟩)
  obtain ⟨l,_,eq⟩ := List.mem_map.mp m
  obtain ⟨M,im,r,sz,_⟩ := finishSpec G l
  have e : select x pool = f l := eq.symm
  refine ⟨M,im,?_,?_⟩
  · unfold emitPool
    change matrix x (select x pool) = _
    rw [e]
    exact matrixExact r
  · intro t ht N rn inn
    obtain ⟨P,_,_,s,sub⟩ := finishSpec G t
    have le : (f t).length ≤ (select x pool).length := h _ (List.mem_map.mpr
      ⟨t,List.mem_cons_of_mem _ ht,rfl⟩)
    rw [e] at le
    exact (card_le_card (sub _ rn inn)).trans (s ▸ le.trans sz.le)

end Extract

/- GearoidDC / Codex. Lift the actual sampled action list to the registered LP. -/
namespace Extract
open H3Test H3Bits IMCounter

open OMA.S_arxiv_1812_05930 Finset
variable {n : ℕ} {G : SimpleGraph (Fin n)} {M : Finset (Sym2 (Fin n))}
  {p : Arc} {e : Sym2 (Fin n)}

noncomputable def vector (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) : ℝ :=
  (mass (graphBits G) (enc e) : ℝ) / denom (graphBits G)

lemma quotaSpec (im : inducedMatching G M) (ne : M.Nonempty) :
    let x := graphBits G
    M.card ≤ quota x ∧ quota x ≤ x.length ∧ (sample x).length = (ticks 5 x).length := by
  let x := graphBits G
  let l := (choices x).filter (goodQ x)
  have hc : M.card ∈ choices x := by
    have le : M.card ≤ x.length := countBound im
    have pos := card_pos.mpr ne
    exact List.mem_map.mpr ⟨M.card - 1,List.mem_range.mpr (by omega),by omega⟩
  have hm : M.card ∈ l := List.mem_filter.mpr ⟨hc,succeeds im ne⟩
  obtain ⟨mem,gt⟩ := topSpec 0 l id _ hm
  obtain ⟨m,h⟩ := List.mem_filter.mp mem
  refine ⟨gt _ hm,?_,of_decide_eq_true h⟩
  obtain ⟨k,hk,hk'⟩ := List.mem_map.mp m
  exact le_trans (le_of_eq hk'.symm) (List.mem_range.mp hk)

lemma sameCode (e : Sym2 (Fin n)) (a b : Fin n) :
    same (enc e) (code a b) = true ↔ e = s(a,b) := by
  obtain ⟨i,j,h,g⟩ := rep e
  rw [h,same_eq,g]

lemma agg (G : SimpleGraph (Fin n)) (S : Finset (Sym2 (Fin n))) (q : ℕ)
    (l : Chosen) (valid : ∀ c ∈ l, c ∈ menu (graphBits G)) (f : Arc → ℕ)
    (hf : ∀ i j, G.Adj i j → f (code i j) = if s(i,j) ∈ S then q else 0) :
    (∑ e ∈ S, (l.map fun c => if same (enc e) c then q else 0).sum) =
      (l.map f).sum := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have ih' := ih (fun a ha => valid a (List.mem_cons_of_mem _ ha))
    obtain ⟨i,j,rfl,hij⟩ := menu_iff.mp (valid c List.mem_cons_self)
    simp only [List.map_cons,List.sum_cons,sum_add_distrib,ih',hf i j hij,sameCode]
    simp

lemma massBlock (G : SimpleGraph (Fin n))
    (valid : ∀ c ∈ sample (graphBits G), c ∈ menu (graphBits G))
    {e} (he : e ∈ edges G) :
    ∑ f ∈ incidentBlock G e, mass (graphBits G) (enc f) =
      total (block (quota (graphBits G))) (sample (graphBits G)) (enc e) := by
  apply agg G _ _ _ valid
  intro a b adj
  obtain ⟨i,j,u,v⟩ := rep e
  rw [u,v]
  simp only [block,touchBlock _ _ _ _ adj]

lemma denomPos (x : Bits) : 0 < denom x := by unfold denom; positivity

theorem initial (im : inducedMatching G M) (ne : M.Nonempty) :
    feasible G (vector G) ∧ (M.card : ℝ) ≤ (∑ e ∈ edges G, vector G e) + 1 := by
  let x := graphBits G
  obtain ⟨lb,ub,ok⟩ := quotaSpec im ne
  obtain ⟨valid,_,cert⟩ := trialFacts G (quota x) ub
  change (trial (graphBits G) (quota x)).length = (ticks 5 (graphBits G)).length at ok
  rw [if_pos ok] at cert
  have pos : 0 < (denom x : ℝ) := by exact_mod_cast denomPos x
  refine ⟨⟨fun _ _ => by unfold vector; positivity,?_⟩,?_⟩
  · intro e he
    unfold vector
    rw [← Finset.sum_div,← Nat.cast_sum,massBlock G valid he]
    apply (div_le_iff₀ pos).mpr
    rw [one_mul]
    exact_mod_cast cert _ (List.mem_toFinset.mpr (encMenu he))
  have eq : (∑ e ∈ edges G, mass x (enc e)) = (x.length+1)^5 * quota x := by
    have h := agg G (edges G) (quota x) (sample x) valid (fun _ => quota x)
      (by intro i j ij; simp [edges,ij])
    have len : (sample x).length = (ticks 5 x).length := ok
    rw [List.map_const', List.sum_replicate,len,ticksLength,nsmul_eq_mul,Nat.cast_id] at h
    exact h
  change (M.card : ℝ) ≤ (∑ e ∈ edges G, (mass x (enc e) : ℝ) / denom x) + 1
  rw [← Finset.sum_div,← Nat.cast_sum,eq,← sub_le_iff_le_add,le_div_iff₀ pos]
  have low : (M.card : ℝ) ≤ quota x := by exact_mod_cast lb
  have top : (M.card : ℝ) ≤ x.length := by exact_mod_cast countBound im
  unfold denom
  push_cast
  linarith only [mul_le_mul_of_nonneg_left low (show (0:ℝ) ≤ (x.length+1:ℝ)^5 by positivity),
    mul_le_mul_of_nonneg_right top (show (0:ℝ) ≤ (x.length+1:ℝ)^4 by positivity),
    show (0:ℝ) ≤ (x.length+1:ℝ)^4 by positivity]

end Extract

/- Integer tests for the five vertex-price rows. Row indices are list
   positions so duplicate atoms remain distinct. GearoidDC / Codex. -/
namespace Extract
open H3Test H3Bits IMCounter

open OMA.S_arxiv_1812_05930 Finset
lemma idx (z : Request) : (indices z).toFinset.card = z.2.length := by rw [indices,List.toFinset_card_of_nodup List.nodup_range,List.length_range]

def Sized (z : Request) : Prop :=
  let L := z.1.1.length+1
  z.2.length ≤ L^2 ∧ ∀ i ∈ (indices z).toFinset, ∀ v ∈ vertices z.1.1,
    target z i v ≤ L^10 ∧ offer z i v ≤ L^10

set_option maxHeartbeats 600000 in
theorem testBound {z : Request} (hz : Sized z) :
    let l := bids z
    (∀ v ∈ l, v ∈ vertices z.1.1) ∧ l.length ≤ (timeList z).length ∧
    (∀ i ∈ (indices z).toFinset, debts z i ≤ (z.1.1.length+1)^29) ∧
    (if rejects z then
      ∀ v ∈ vertices z.1.1, score (indices z).toFinset (offer z) (debts z) v <
        score (indices z).toFinset (target z) (debts z) v
     else ∀ i ∈ (indices z).toFinset, total (target z) l i ≤
        total (offer z) l i + (z.1.1.length+1)^29) := by
  let L := z.1.1.length+1
  have bd (v) (hv : v ∈ vertices z.1.1) (i) (hi : i ∈ (indices z).toFinset) :=
    hz.2 i hi v hv
  have en : (timeList z).length*((indices z).toFinset.card*(L^10)^2) ≤ (L^29)^2 := by
    rw [idx,timeEq,ticksLength]
    apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hz.1))
    change L^30*(L^2*(L^10)^2) ≤ (L^29)^2
    apply le_trans (b := L^52) (by exact le_of_eq (by ring))
    exact Nat.pow_le_pow_right (by unfold L; omega) (by decide : 52 ≤ 29*2) |>.trans
      (le_of_eq (pow_mul L 29 2))
  obtain ⟨mem,sz,cap,h⟩ := historyCertificate bd (timeList z) (L^29) en
  refine ⟨mem,sz,cap,?_⟩
  change (bids z).length ≤ (timeList z).length at sz
  change (if (bids z).length = (timeList z).length then _ else _) at h
  split
  · rename_i e
    have lt := of_decide_eq_true e
    rw [if_neg (by omega)] at h
    exact h
  · rename_i e
    have le : ¬ (bids z).length + 1 ≤ (timeList z).length := fun f => e (decide_eq_true f)
    rw [if_pos (by omega)] at h
    exact h

end Extract

/- GearoidDC / Codex. Specializations and adaptations from the private
   211000 IM proof (im-lean-1812 and induced-matching-h2-private).
   Credits @ryansolves, @chillout222 and the H2 integration team.
   No changes to the H2 sources. -/
namespace Extract
open IM Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

variable [DecidableRel G.Adj] {Q : ℝ}

def Fresh (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (L : Fin n → ℝ)
    (Q : ℝ) (P : Finset (Sym2 (Fin n))) : Prop :=
  ∃ q, priceOn G (free G A P) L q ∧
    (∑ i, q i) + 1.25*degreeBound G*P.card + 500*P.card ≤ Q

def CutTests (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : Finset (Fin n))
    (L p : Fin n → ℝ) (Q : ℝ) : Prop :=
  ∀ z : ℝ, 0 < z → z < 1 →
    let H := A.filter fun i => 0.50075 < L i
    let U := A.filter fun i => 4*p i < z ∧ ∃ j ∈ H, G.Adj j i
    ∃ R P, R ⊆ H ∧ P ⊆ inside G A ∧ inducedMatching G P ∧ P.card = R.card ∧
      (∀ j ∈ U, ∃ i ∈ R, G.Adj i j) ∧
      (∀ e ∈ P, ∃ i ∈ R, ∃ j ∈ U, e = s(i,j)) ∧ Fresh G A L Q P

def HotTest (G : SimpleGraph (Fin n)) (F : Finset (Fin n))
    (L : Fin n → ℝ) (Q : ℝ) : Prop :=
  ∀ u v : Sym2 (Fin n) → Fin n, (∀ e, s(u e,v e) = e ∧ L (v e) ≤ L (u e)) →
    let T := (inside G F).filter fun e => 0.82 ≤ L (u e) ∧ 0.475 ≤ L (v e)
    ∃ P, P ⊆ T ∧ inducedMatching G P ∧
      (∀ a b, G.Adj a b → s(a,b) ∈ T → ∃ e ∈ P, ∃ i ∈ e, G.Adj a i ∨ G.Adj b i) ∧
      Fresh G F L Q P

lemma renewal {L : Fin n → ℝ} (prices : Fresh G A L Q M) (S : Finset (Fin n))
    (sz : S.card ≤ M.card) :
    ∃ q, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) ≤ Q - 500*M.card ∧
      (∀ i ∈ around G S, 1.25 ≤ q i) ∧
      ∀ i ∈ free G A M, ∀ j ∈ free G A M, G.Adj i j →
        0 < L j → L j ≤ L i → rate (L i) (L j) ≤ charge L q i j := by
  classical
  obtain ⟨p,hp,cost⟩ := prices
  let U := around G S
  have eq : degreeBound G = G.maxDegree := by unfold degreeBound; congr 1
  have card : U.card ≤ M.card * degreeBound G := by
    apply le_trans _ (Nat.mul_le_mul_right _ sz)
    apply card_biUnion_le_card_mul
    intro i hi
    rw [G.card_neighborFinset_eq_degree,eq]
    exact G.degree_le_maxDegree _
  let q := fun i => p i + if i ∈ U then (1.25:ℝ) else 0
  have le (i) : p i ≤ q i := le_add_of_nonneg_right (by split <;> norm_num)
  refine ⟨q,fun i => (hp.1 i).trans (le i),?_,?_,?_⟩
  · unfold q
    rw [sum_add_distrib,← sum_filter]
    have uu : univ.filter (fun i => i ∈ U) = U := by ext; simp
    rw [uu,sum_const,nsmul_eq_mul]
    have bound : (U.card : ℝ) ≤ (M.card : ℝ)*degreeBound G := by exact_mod_cast card
    linarith only [bound,cost]
  · intro i hi
    change i ∈ U at hi
    simp only [q,if_pos hi]
    linarith [hp.1 i]
  · intro i hi j hj adj pos ord
    apply (row_rate pos ord (hp.2 i hi j hj adj ord)).trans
    have pi := pos.trans_le ord
    exact add_le_add (mul_le_mul_of_nonneg_right (le i) (by positivity))
      (mul_le_mul_of_nonneg_right (le j) (by positivity))

lemma payCut {L p : Fin n → ℝ} (sep : separated G A L)
    (prices : CutTests G A L p Q) (init : priceOn G A L p)
    (z : ℝ) (zp : 0 < z) (zl : z < 1) :
    ∃ q, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) ≤ Q ∧
      ∀ a ∈ A, ∀ b ∈ A, G.Adj a b → 0 < L b → L b ≤ L a →
        bill (L a) (L b) (p a) (p b) z ≤ charge L q a b := by
  classical
  let H := A.filter fun i => 0.50075 < L i
  let U := A.filter fun i => 4*p i < z ∧ ∃ j ∈ H, G.Adj j i
  obtain ⟨R,P,rh,pA,im,sz,cov,ends,fresh⟩ := prices z zp zl
  obtain ⟨q,nn,cost,pay,rest⟩ := renewal fresh R sz.ge
  refine ⟨q,nn,by linarith only [cost,Nat.cast_nonneg (α:=ℝ) P.card],?_⟩
  intro a ha b hb ab lp ord
  have hp := lp.trans_le ord
  have x := mul_nonneg (nn a) (by positivity : 0 ≤ 1/L a)
  have y := mul_nonneg (nn b) (by positivity : 0 ≤ 1/L b)
  have nnc : 0 ≤ charge L q a b := add_nonneg x y
  unfold bill
  by_cases sm : z < stay (p a) (p b)
  · have m : max (p a) (p b) < 1.25-0.375*z := by
      have j := (lt_min_iff.mp sm).2
      rcases lt_max_iff.mp j with j|j <;> linarith
    have low : ¬ 4*p b < z := by
      linarith only [m,le_max_left (p a) (p b),asym init ha hb ab]
    rw [if_pos sm,if_neg low,add_zero]
    have alt (i) (hi : i ∈ A) (pi : p i ≤ max (p a) (p b)) :
        i ∈ free G A P ∨ (L i ≤ 0.54 ∧ 1.25 ≤ q i) := by
      by_cases g : i ∈ around G R
      · obtain ⟨j,hj,ji⟩ := memAround.mp g
        obtain ⟨ja,jl⟩ := mem_filter.mp (rh hj)
        have u := (sep j ja i hi ji).resolve_left (not_le.mpr jl)
        exact .inr ⟨by linarith,pay i g⟩
      left
      apply memFree.mpr
      refine ⟨hi,?_⟩
      intro e he j hj ij
      obtain ⟨u,hu,v,hv,rfl⟩ := ends e he
      rcases Sym2.mem_iff.mp hj with rfl|rfl
      · exact g (memAround.mpr ⟨_,hu,ij.symm⟩)
      · obtain ⟨ja,pj,_⟩ := mem_filter.mp hv
        linarith only [asym init hi ja ij,pi,pj,m]
    rcases alt a ha (le_max_left ..) with fa|⟨lo,pay⟩
    · rcases alt b hb (le_max_right ..) with fb|⟨lo,pay⟩
      · exact rest _ fa _ fb ab lp ord
      · exact (rateTwo ..).trans ((paid lp lo pay).trans (le_add_of_nonneg_left x))
    · exact (rateTwo ..).trans ((paid hp lo pay).trans (le_add_of_nonneg_right y))
  · rw [if_neg sm,zero_add]
    split
    · rename_i cheap
      unfold boost
      split
      · rename_i g
        have h : b ∈ U := mem_filter.mpr ⟨hb,cheap,a,mem_filter.mpr ⟨ha,g.2⟩,ab⟩
        have y' := mul_le_mul_of_nonneg_right (pay b (memAround.mpr (cov b h)))
          (by positivity : 0 ≤ 1/L b)
        exact y'.trans (le_add_of_nonneg_left x)
      · exact nnc
    · exact nnc

set_option maxHeartbeats 800000 in
lemma payHot {F : Finset (Fin n)} (hx : feasible G x) (A : Finset (Fin n))
    (prices : HotTest G F (star (inside G A) x) Q) :
    let L := star (inside G A) x
    ∃ p, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) ≤ Q ∧
      ∀ a ∈ F, ∀ b ∈ F, G.Adj a b → 0 < L b → L b ≤ L a →
        third (L a) (L b) ≤ charge L p a b := by
  classical
  intro L
  obtain ⟨u,v,rep⟩ := orient L
  let T := (inside G F).filter fun e => 0.82 ≤ L (u e) ∧ 0.475 ≤ L (v e)
  obtain ⟨P,pt,pi,blockP,fr⟩ := prices u v rep
  obtain ⟨q,nn,cost,pay,rest⟩ := renewal fr (P.image v) card_image_le
  let B := P.biUnion fun e => hot G L (u e) 0.19 ∪ hot G L (v e) 0.54
  have sz : B.card ≤ P.card * 167 := by
    apply card_biUnion_le_card_mul
    intro e he
    obtain ⟨a,b⟩ := (mem_filter.mp (pt he)).2
    have h : (hot G L (u e) 0.19).card ≤ 100 :=
      hotSize hx (by norm_num) (by change 1 + _ ≤ L _ + _; linarith only [a])
    have l : (hot G L (v e) 0.54).card ≤ 67 :=
      hotSize hx (by norm_num) (by change 1 + _ ≤ L _ + _; linarith only [b])
    exact (card_union_le ..).trans (Nat.add_le_add h l)
  let p := fun i => q i + if i ∈ B then (2.9:ℝ) else 0
  have le (i) : q i ≤ p i := le_add_of_nonneg_right (by split <;> norm_num)
  have pp (i) := (nn i).trans (le i)
  refine ⟨p,pp,?_,?_⟩
  · unfold p
    rw [sum_add_distrib,← sum_filter]
    have uu : univ.filter (fun i => i ∈ B) = B := by ext; simp
    rw [uu,sum_const,nsmul_eq_mul]
    have bs : (B.card : ℝ) ≤ P.card * (167:ℝ) := by exact_mod_cast sz
    linarith only [cost,bs,Nat.cast_nonneg (α:=ℝ) P.card]
  intro a ha b hb ab lp ord
  have hp := lp.trans_le ord
  have ap := mul_nonneg (pp a) (by positivity : 0 ≤ 1/L a)
  have bp := mul_nonneg (pp b) (by positivity : 0 ≤ 1/L b)
  have touch (i) (hi : i ∈ F) (il : 0.19 < L i) :
      i ∈ free G F P ∨ 2.9 ≤ p i ∨ (L i ≤ 0.54 ∧ 1.25 ≤ p i) := by
    by_cases g : i ∈ free G F P
    · exact .inl g
    right
    by_cases hit : i ∈ B
    · left
      simp only [p,if_pos hit]
      linarith [nn i]
    rw [memFree] at g
    have h : ¬ ∀ e ∈ P, ∀ j ∈ e, ¬ G.Adj i j := fun z => g ⟨hi,z⟩
    push Not at h
    obtain ⟨e,he,j,hj,ij⟩ := h
    have mem : j = u e ∨ j = v e := Sym2.mem_iff.mp
      (show j ∈ s(u e,v e) by rw [(rep e).1]; exact hj)
    rcases mem with hjj|hjj <;> rw [hjj] at ij
    · exact (hit (mem_biUnion.mpr ⟨e,he,mem_union_left _
        (mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr ij.symm,il⟩)⟩)).elim
    · right
      refine ⟨le_of_not_gt fun t => hit (mem_biUnion.mpr ⟨e,he,mem_union_right _
        (mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr ij.symm,t⟩)⟩),?_⟩
      exact (pay i (memAround.mpr ⟨_,mem_image_of_mem v he,ij.symm⟩)).trans (le i)
  have full (i) (pos : 0 < L i) (g : 2.9 ≤ p i) : 2.9 ≤ p i*(1/L i) := by
    have one : L i ≤ 1 := starOne hx i
    rw [← mul_div_assoc,mul_one]
    exact (le_div_iff₀ pos).mpr (by linarith)
  unfold third
  split
  · rename_i h
    have t : s(a,b) ∈ T := by
      apply mem_filter.mpr
      refine ⟨pairIn.mpr ⟨ab,ha,hb⟩,?_⟩
      have g := (rep s(a,b)).2
      rcases Sym2.eq_iff.mp (rep s(a,b)).1 with ⟨e,f⟩|⟨e,f⟩ <;>
        rw [e,f] at g ⊢
      · exact h
      · constructor <;> linarith [h.1,h.2]
    have bd : 1.25*(1/L b) ≤ 2.9 := by
      rw [← mul_div_assoc,mul_one]
      exact (div_le_iff₀ lp).mpr (by linarith [h.2])
    obtain ⟨e,he,i,hi,adj⟩ := blockP a b ab t
    unfold charge
    rcases adj with ai|bi
    · rcases touch a ha (by linarith [h.1]) with j|j|j
      · exact ((memFree.mp j).2 _ he _ hi ai).elim
      · linarith only [bd,full a hp j,bp]
      · linarith [j.1,h.1]
    · rcases touch b hb (by linarith [h.2]) with j|j|j
      · exact ((memFree.mp j).2 _ he _ hi bi).elim
      · linarith only [bd,full b lp j,ap]
      · exact (mul_le_mul_of_nonneg_right j.2 (by positivity)).trans (le_add_of_nonneg_left ap)
  split
  · rename_i bl
    unfold charge
    rcases touch a ha (bl.trans_le ord) with fa|j|j
    · rcases touch b hb bl with fb|j|j
      · exact (rest a fa b fb ab lp ord).trans (add_le_add
          (mul_le_mul_of_nonneg_right (le a) (by positivity))
          (mul_le_mul_of_nonneg_right (le b) (by positivity)))
      · linarith only [rateTwo (L a) (L b),full b lp j,ap]
      · linarith only [rateTwo (L a) (L b),paid lp j.1 j.2,ap]
    · linarith only [rateTwo (L a) (L b),full a hp j,bp]
    · linarith only [rateTwo (L a) (L b),paid hp j.1 j.2,bp]
  · exact add_nonneg ap bp

theorem insufficient (hx : feasible G x) {F : Finset (Fin n)} (sub : F ⊆ A)
    (cap : capped G A x) (sep : separated G F (star (inside G A) x))
    {p : Fin n → ℝ} (hp : priceOn G F (star (inside G A) x) p)
    (cost : (∑ i, p i) ≤ Q)
    (cuts : CutTests G F (star (inside G A) x) p Q)
    (hotT : HotTest G F (star (inside G A) x) Q)
    (small : Q < 2 * ∑ e ∈ inside G F, x e) : False := by
  classical
  let L := star (inside G A) x
  obtain ⟨a,b,rep⟩ := orient L
  let S := (inside G F).filter fun e => 0 < x e
  have incl : S ⊆ inside G A := (filter_subset ..).trans (monoIn sub)
  have total : (∑ e ∈ S, x e) = ∑ e ∈ inside G F, x e := by
    refine sum_subset (filter_subset ..) ?_
    intro e he out
    have g := hx.1 _ (memIn.mp he).1
    exact le_antisymm (le_of_not_gt fun t => out (mem_filter.mpr ⟨he,t⟩)) g
  have data (e) (he : e ∈ S) : G.Adj (a e) (b e) ∧ a e ∈ F ∧ b e ∈ F ∧
      0 < L (b e) ∧ L (b e) ≤ L (a e) := by
    have j : s(a e,b e) ∈ inside G F := by rw [(rep e).1]; exact (mem_filter.mp he).1
    obtain ⟨ab,ai,bi⟩ := pairIn.mp j
    refine ⟨ab,ai,bi,starPos hx (incl he) (mem_filter.mp he).2 ?_,(rep e).2⟩
    exact (show b e ∈ s(a e,b e) → b e ∈ e from fun h => by rw [(rep e).1] at h; exact h) (Sym2.mem_mk_right ..)
  have result : 2.48*(∑ e ∈ S, x e) ≤ 1.24*Q + 45*(0:ℝ) := by
    apply weighted S x (fun e => L (a e)) (fun e => L (b e))
      (fun e => p (a e)) (fun e => p (b e)) Q 0
    · intro e he
      obtain ⟨ab,ai,bi,lp,ord⟩ := data e he
      refine ⟨(mem_filter.mp he).2.le,lp,ord,starOne hx _,?_,
        cap _ (sub ai) _ (sub bi) ab,hp.2 _ ai _ bi ab ord⟩
      exact (sep _ ai _ bi ab).elim (fun h => ord.trans h) id
    · exact (chargeBound hx A incl a b (fun e => (rep e).1) p hp.1).trans cost
    · intro z zp zl
      obtain ⟨q,nn,c,j⟩ := payCut sep cuts hp z zp zl
      apply le_trans _ ((chargeBound hx A incl a b (fun e => (rep e).1) q nn).trans c)
      apply sum_le_sum
      intro e he
      obtain ⟨ab,ai,bi,lp,ord⟩ := data e he
      exact mul_le_mul_of_nonneg_left (j _ ai _ bi ab lp ord) (mem_filter.mp he).2.le
    · obtain ⟨q,nn,c,j⟩ := payHot hx A hotT
      rw [mul_zero,add_zero]
      apply le_trans _ ((chargeBound hx A incl a b (fun e => (rep e).1) q nn).trans c)
      apply sum_le_sum
      intro e he
      obtain ⟨ab,ai,bi,lp,ord⟩ := data e he
      exact mul_le_mul_of_nonneg_left (j _ ai _ bi ab lp ord) (mem_filter.mp he).2.le

  rw [total] at result
  linarith only [result,small]

end
end Extract

/- GearoidDC / Codex. Fuel by H3Test.potential, actual matrix action lists. -/
namespace Extract
open H3Test H3Bits IMCounter

open OMA.S_arxiv_1812_05930 Finset
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)}
  {M N : Finset (Sym2 (Fin n))} {l U : Chosen} {i j : Fin n}
  {c : Arc → ℕ} {w : Sym2 (Fin n) → ℚ}

structure Finished (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (w : Sym2 (Fin n) → ℚ) (M : Finset (Sym2 (Fin n))) : Prop where
  ok : Valid G A M
  blocks : Blocks G A M
  privateOne : ∀ e ∈ M, IM.one G (IM.free G A (M.erase e))
  cheapest : ∀ e ∈ M, ∀ f ∈ IM.inside G (IM.free G A (M.erase e)), w e ≤ w f

lemma stopped (h : Rep l M) (u : Rep U (IM.inside G A)) (v : Valid G A M)
    (cost : Costs G A c w) (none : options (graphBits G) U l c = []) :
    Finished G A w M := by
  have no (s : Chosen) (m : s ∈ options (graphBits G) U l c) : False := by simp [none] at m
  have noReplace (e : Arc) (he : e ∈ l) (f : Arc)
      (hf : f ∈ avail (graphBits G) U (dropEdge l e)) :
      (∀ s, s ∉ adds (graphBits G) U (f :: dropEdge l e)) ∧ c e ≤ c f := by
    have ban (s : Chosen) (hs : s ∈ adds (graphBits G) U (f :: dropEdge l e) ++
          (if decide (c f + 1 ≤ c e) then [f::dropEdge l e] else [])) : False :=
      no s (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨e,he,
        List.mem_flatMap.mpr ⟨f,hf,hs⟩⟩)))
    refine ⟨fun s hs => ban s (List.mem_append.mpr (.inl hs)),?_⟩
    by_contra! less
    have q : c f + 1 ≤ c e := less
    exact ban (f::dropEdge l e) (List.mem_append.mpr (.inr (by simp [q])))
  refine ⟨v,?_,?_,?_⟩
  · intro e he
    by_contra! free
    obtain ⟨a,b,_,g⟩ := (available h u).2 e (IM.inFree.mpr ⟨he,free⟩)
    exact no _ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,g,rfl⟩)))
  · intro e he N sub im
    apply card_le_one_iff.mpr
    intro f g hf hg
    obtain ⟨i,j,rfl,ij⟩ := h.2 _ he
    have dr := dropRep h i j
    obtain ⟨a,b,rfl,ab⟩ := (available dr u).2 f (sub hf)
    by_contra neq
    have fresh : g ∈ IM.inside G (IM.free G A (insert s(a,b) (M.erase s(i,j)))) := by
      obtain ⟨ga,clear⟩ := IM.inFree.mp (sub hg)
      apply IM.inFree.mpr
      refine ⟨ga,?_⟩
      intro t ht cr
      rcases mem_insert.mp ht with rfl|m
      · exact neq (IM.imCross im hg hf cr).symm
      · exact clear t m cr
    obtain ⟨k,z,_,kz⟩ := (available (repCons dr a b) u).2 g fresh
    exact (noReplace _ ij _ ab).1 _ (List.mem_map.mpr ⟨_,kz,rfl⟩)
  · intro e he f hf
    obtain ⟨i,j,rfl,ij⟩ := h.2 _ he
    obtain ⟨a,b,rfl,ab⟩ := (available (dropRep h i j) u).2 _ hf
    rw [← cost _ _ (v.1 he),← cost _ _ (IM.inFree.mp hf).1]
    exact_mod_cast (noReplace _ ij _ ab).2

lemma reach (u : Rep U (IM.inside G A)) (cost : Costs G A c w)
    (fuel : Bits) (h : Rep l M) (v : Valid G A M)
    (en : potential (IM.inside G A) w M ≤ fuel.length) :
    ∃ P, Rep (fuel.foldl (fun s _ => move (graphBits G) U c s) l) P ∧ Finished G A w P := by
  induction fuel generalizing l M with
  | nil =>
    refine ⟨M,h,stopped h u v cost ?_⟩
    cases eq : options (graphBits G) U l c with
    | nil => rfl
    | cons t ts =>
      obtain ⟨P,r,ok,imp⟩ := improves h u v cost (t:=t) (by simp [eq])
      have drop := potentialDrop ok.1 imp
      simp only [List.length_nil] at en
      omega
  | cons a t ih =>
    rw [List.foldl_cons]
    cases eq : options (graphBits G) U l c with
    | nil =>
      have same : move (graphBits G) U c l = l := by simp [move,eq]
      rw [same,foldSteps,Function.iterate_fixed same]
      exact ⟨_,h,stopped h u v cost eq⟩
    | cons s ss =>
      obtain ⟨P,r,ok,imp⟩ := improves h u v cost (t:=s) (by simp [eq])
      have drop := potentialDrop ok.1 imp
      have step : move (graphBits G) U c l = s := by simp [move,eq]
      rw [step]
      apply ih r ok
      rw [List.length_cons] at en
      omega

theorem searchSpec (u : Rep U (IM.inside G A)) (cost : Costs G A c w) :
    ∃ P, Rep (search (graphBits G) U c) P ∧ Finished G A w P := by
  apply reach u cost _ (M:=∅) (by simp [H3Test.Rep]) ⟨empty_subset _,by simp [inducedMatching]⟩
  apply le_trans (potentialBound _ _ (empty_subset _))
  rw [ticksLength]
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_right
  rw [← card_image_of_injective (IM.inside G A) encInj]
  apply le_trans _ (menu_le G)
  apply card_le_card
  intro p hp
  obtain ⟨e,he,rfl⟩ := mem_image.mp hp
  exact List.mem_toFinset.mpr (encMenu (IM.memIn.mp he).1)

end Extract

/- GearoidDC / Codex, private H3 extraction. The output stage checks the
   best saturated candidate. No budget or price oracle is a parameter. -/
namespace Extract
open H3Test H3Bits IMCounter

open OMA.S_arxiv_1812_05930 Finset
/-- An unconditional comparison for the very same machine. -/
theorem validOutput (n : ℕ) (G : SimpleGraph (Fin n)) :
    ∃ M, MaximalIM G M ∧ algorithm (graphBits G) = matchingBits M ∧
      (∀ N, inducedMatching G N → (N.card : ℝ) ≤
        (2 * (degreeBound G : ℝ))*M.card) ∧
      ∀ t ∈ pool (graphBits G), ∀ N, Rep t N → inducedMatching G N → N.card ≤ M.card := by
  obtain ⟨M,im,bits,dominates⟩ := poolSpec G (pool (graphBits G))
  exact ⟨M,im,bits,fun N h => by exact_mod_cast maximalBound im h,dominates⟩

/-- Only the mathematical extraction on this fixed list remains. -/
def PoolBound : Prop := ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), IM.LocalWitness G (vector G) → (edges G).Nonempty →
  ∀ k : ℕ, 1 ≤ k →
    (∀ t ∈ pool (graphBits G), ∀ N, Rep t N → inducedMatching G N → N.card ≤ k) →
    (∑ e ∈ edges G, vector G e) + 1 ≤ (5/8 * (degreeBound G : ℝ) + 300000) * k

end Extract

/- GearoidDC / Codex. Exact list-to-vertex interface. -/
namespace Extract
open H3Test H3Bits IMCounter

open OMA.S_arxiv_1812_05930 Finset
open IM
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B F H U : Finset (Fin n)}
  {M N : Finset (Sym2 (Fin n))} {l t : Chosen} {i j : Fin n} {v u : VList}

structure VRep (v : VList) (A : Finset (Fin n)) : Prop where
  nd : v.Nodup
  val : ∀ a ∈ v, ∃ i ∈ A, a = i.val
  all : ∀ i ∈ A, i.val ∈ v

lemma VRep.mem (r : VRep v A) (i : Fin n) : i.val ∈ v ↔ i ∈ A := by
  refine ⟨fun h => ?_,r.all _⟩
  obtain ⟨a,ha,e⟩ := r.val _ h
  exact (Fin.ext e : i = a).symm ▸ ha

lemma VRep.hasIff (r : VRep v A) (i : Fin n) : has v i.val = true ↔ i ∈ A := by
  simp [has, r.mem i]

lemma VRep.image (r : VRep v A) : v.toFinset = A.image Fin.val := by
  ext a
  rw [List.mem_toFinset,mem_image]
  constructor
  · intro h
    obtain ⟨i,hi,e⟩ := r.val a h
    exact ⟨i,hi,e.symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact r.all i hi

lemma VRep.size (r : VRep v A) : v.length = A.card := by
  rw [← List.toFinset_card_of_nodup r.nd,r.image,card_image_of_injective _ Fin.val_injective]

lemma VRep.filter (r : VRep v A) {p : ℕ → Bool} (sub : B ⊆ A)
    (test : ∀ i ∈ A, p i.val = true ↔ i ∈ B) :
    VRep (v.filter p) B := by
  refine ⟨r.nd.filter _,?_,?_⟩
  · intro a ha
    obtain ⟨av,g⟩ := List.mem_filter.mp ha
    obtain ⟨i,hi,rfl⟩ := r.val a av
    exact ⟨i,(test i hi).mp g,rfl⟩
  · intro i hi
    exact List.mem_filter.mpr ⟨r.all _ (sub hi),(test i (sub hi)).mpr hi⟩

lemma allV (G : SimpleGraph (Fin n)) :
    VRep (vertices (graphBits G)) (univ : Finset (Fin n)) := by
  rw [vertices_eq,finRange_map_val_mo]
  exact ⟨List.nodup_range,fun i hi => ⟨⟨i,List.mem_range.mp hi⟩,mem_univ _,rfl⟩,
    fun i _ => List.mem_range.mpr i.isLt⟩

lemma vertexMenu (G : SimpleGraph (Fin n)) (r : VRep v A) :
    H3Test.Rep (induced (graphBits G) v) (inside G A) := by
  constructor
  · intro p hp
    obtain ⟨mem,g⟩ := List.mem_filter.mp hp
    obtain ⟨i,j,rfl,adj⟩ := menu_iff.mp mem
    have h := Bool.and_eq_true _ _ |>.mp g
    exact ⟨i,j,rfl,pairIn.mpr ⟨adj,(r.hasIff i).mp h.1,(r.hasIff j).mp h.2⟩⟩
  · intro e he
    induction e using Sym2.inductionOn with
    | _ i j =>
      obtain ⟨adj,a,b⟩ := pairIn.mp he
      exact ⟨i,j,rfl,List.mem_filter.mpr ⟨menu_iff.mpr ⟨i,j,rfl,adj⟩,
        (Bool.and_eq_true _ _).mpr ⟨(r.hasIff i).mpr a,(r.hasIff j).mpr b⟩⟩⟩

lemma noTouch (G : SimpleGraph (Fin n)) (r : H3Test.Rep l M) (i : Fin n) :
    (!(l.any (near (graphBits G) i.val))) = true ↔ ∀ e ∈ M, ∀ j ∈ e, ¬ G.Adj i j := by
  simp only [Bool.not_eq_true',List.any_eq_false]
  constructor
  · intro h e he j hj
    obtain ⟨a,b,rfl,g⟩ := r.2 _ he
    have f := h _ g
    simp only [near,code,Bool.or_eq_true,entry_eq] at f
    rcases Sym2.mem_iff.mp hj with rfl|rfl <;> tauto
  · intro h p hp
    obtain ⟨a,b,rfl,ab⟩ := r.1 _ hp
    simp only [near,code,Bool.or_eq_true,entry_eq]
    exact fun g => g.elim (h _ ab a (Sym2.mem_mk_left ..)) (h _ ab b (Sym2.mem_mk_right ..))

lemma aliveRep (G : SimpleGraph (Fin n)) (r : VRep v A) (h : H3Test.Rep l M) :
    VRep (alive (graphBits G) v l) (free G A M) :=
  r.filter (fun _ m => (memFree.mp m).1) (fun i hi => by rw [noTouch G h,memFree,and_iff_right hi])

lemma massCode (G : SimpleGraph (Fin n)) (i j : Fin n) :
    mass (graphBits G) (code i j) = mass (graphBits G) (enc s(i,j)) := by
  unfold mass
  congr 1
  apply List.map_congr_left
  intro p hp
  have good (q : ℕ) (fuel : Bits) : ∀ c ∈ history (menu (graphBits G)).toFinset (block q)
      unitRow (menu (graphBits G)) fuel, c ∈ menu (graphBits G) := by
    apply (histInv (w:=q+1) _ fuel).1
    intro c _ a _
    unfold block unitRow
    split <;> omega
  obtain ⟨a,b,rfl,_⟩ := menu_iff.mp (good _ _ p hp)
  simp only [sameCode,same_eq]

lemma rawExact (G : SimpleGraph (Fin n)) (r : VRep v A) (i : Fin n) (hi : i ∈ A)
    [DecidableRel G.Adj] :
    (rawStar (graphBits G,v) i.val : ℝ) / denom (graphBits G) =
      star (inside G A) (vector G) i := by
  let f := fun j => if entry (graphBits G) i.val j then mass (graphBits G) (i.val,j) else 0
  have e : rawStar (graphBits G,v) i.val = ∑ j ∈ A, f j.val := by
    change (v.map f).sum = _
    rw [← List.sum_toFinset f r.nd,r.image,sum_image (Fin.val_injective.injOn)]
  rw [e,Nat.cast_sum,Finset.sum_div]
  let T := A.filter (G.Adj i)
  have eq : ((inside G A).filter fun e => i ∈ e) = T.image fun j => s(i,j) := by
    ext e
    constructor
    · intro he
      obtain ⟨a,h⟩ := mem_filter.mp he
      obtain ⟨j,rfl⟩ := Sym2.mem_iff_exists.mp h
      obtain ⟨ij,_,aj⟩ := pairIn.mp a
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨aj,ij⟩,rfl⟩
    · intro he
      obtain ⟨j,hj,rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨pairIn.mpr ⟨(mem_filter.mp hj).2,hi,(mem_filter.mp hj).1⟩,Sym2.mem_mk_left ..⟩
  unfold IM.star
  rw [eq,sum_image (by
    intro a _ b _ e
    simp only [Sym2.eq_iff] at e
    grind)]
  unfold T
  rw [sum_filter]
  apply sum_congr rfl
  intro j hj
  change ((if entry (graphBits G) i.val j.val then mass (graphBits G) (code i j) else 0):ℕ) / (denom (graphBits G) : ℝ) = _
  simp only [entry_eq,massCode,vector]
  split <;> simp

end Extract

/- GearoidDC / Codex. The common two-outcome interface for the parallel
   H3Packing.gridOracle and the strict-budget history counter.
   The graph machine uses the latter; no grid accumulator is assumed. -/
namespace Extract
open H3Test H3Bits IMCounter

open OMA.S_arxiv_1812_05930 Finset
noncomputable section

def Coeff (z : Request) (v i : ℕ) : ℝ := amount (atom z i) v
def rhs (z : Request) (i : ℕ) : ℝ := (atom z i).2.1
abbrev Idx (z : Request) := ↥(indices z).toFinset
def Covered (z : Request) (n : ℕ) (p : Fin n → ℝ) :=
  (∀ v, 0 ≤ p v) ∧ (∑ v, p v) ≤ (z.1.2:ℝ)+1 ∧
  ∀ i : Idx z, rhs z i ≤ ∑ v, p v * Coeff z v i
def Packed (z : Request) (n : ℕ) (y : Idx z → ℝ) :=
  (∀ i, 0 ≤ y i) ∧ (∀ v : Fin n, (∑ i, y i * Coeff z v i) ≤ 1) ∧
    (z.1.2:ℝ) < ∑ i, y i * rhs z i

variable {n : ℕ} {z : Request}
def price (z : Request) (v : Fin n) : ℝ := (num z v:ℝ)/den z

lemma denPos (z : Request) : 0 < den z := by
  rw [den,timeEq,ticksLength]
  positivity

lemma fullLength (hz : Sized z) (pass : rejects z = false) :
    (bids z).length = (timeList z).length := by
  have t := (testBound hz).2.1
  have g : ¬ (bids z).length+1 ≤ (timeList z).length := by
    exact of_decide_eq_false pass
  omega

lemma sumFrequency (l : VList) (valid : ∀ i ∈ l, i < n) :
    (∑ v : Fin n, frequency l v) = l.length := by
  induction l with
  | nil => simp [frequency]
  | cons i l ih =>
    let j : Fin n := ⟨i,valid _ List.mem_cons_self⟩
    have e (v : Fin n) : frequency (i::l) v = (if v=j then 1 else 0)+frequency l v := by
      simp [frequency,j,Fin.ext_iff]
    simp only [e,sum_add_distrib,ih (fun a ha => valid a (List.mem_cons_of_mem _ ha))]
    simp [j,add_comm]

lemma collectOffers (l : VList) (valid : ∀ i ∈ l, i < n) (z : Request) (i : ℕ) :
    total (offer z) l i = z.1.2 * ∑ v : Fin n, frequency l v * amount (atom z i) v := by
  induction l with
  | nil => simp [total,frequency]
  | cons k l ih =>
    let j : Fin n := ⟨k,valid _ List.mem_cons_self⟩
    have e (v : Fin n) : frequency (k::l) v = (if v=j then 1 else 0)+frequency l v := by
      simp [frequency,j,Fin.ext_iff]
    change offer z i k + total (offer z) l i = _
    rw [ih (fun a ha => valid a (List.mem_cons_of_mem _ ha))]
    simp only [e,add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul,sum_ite_eq',
      mem_univ,if_true,mul_add]
    rfl

theorem coveredCounter (hz : Sized z) (pass : rejects z = false)
    (vs : vertices z.1.1 = List.range n) (hn : n ≤ z.1.1.length+1)
    (pos : ∀ i : Idx z, 1 ≤ ∑ v : Fin n, amount (atom z i) v) :
    Covered z n (price z) := by
  obtain ⟨mem,_,_,cert⟩ := testBound hz
  simp only [pass,Bool.false_eq_true,if_false] at cert
  have val (i) (hi : i ∈ bids z) : i < n :=
    List.mem_range.mp (vs ▸ mem i hi)
  have len := fullLength hz pass
  have d : 0 < (den z:ℝ) := by exact_mod_cast denPos z
  refine ⟨fun _ => div_nonneg (Nat.cast_nonneg _) d.le,?_,?_⟩
  · unfold price
    rw [← Finset.sum_div,← Nat.cast_sum,div_le_iff₀ d]
    have b : (∑ v : Fin n, num z v) ≤ (z.1.2+1)*den z := by
      unfold num den
      rw [sum_add_distrib,← mul_sum,sumFrequency _ val,len,sum_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
      nlinarith only [Nat.mul_le_mul_right (timeList z).length hn]
    exact_mod_cast b
  intro i
  have b := cert _ i.property
  have eq : total (target z) (bids z) i = (timeList z).length * (atom z i).2.1 := by
    change ((bids z).map (fun _ => (atom z i).2.1)).sum = _
    rw [List.map_const', List.sum_replicate,len,nsmul_eq_mul,Nat.cast_id]
  rw [eq,collectOffers _ val] at b
  have tt : (timeList z).length = (z.1.1.length+1)^29 * (z.1.1.length+1) := by
    rw [timeEq,ticksLength,pow_succ]
  have pay : (atom z i).2.1 * den z ≤ ∑ v : Fin n, num z v * amount (atom z i) v := by
    simp only [num,den,add_mul _ (timeList z).length _,sum_add_distrib,
      mul_assoc ((z.1.1.length+1)*z.1.2),← mul_sum]
    have c := Nat.mul_le_mul_left (z.1.1.length+1) b
    have e := Nat.mul_le_mul_left (timeList z).length (pos i)
    linarith only [c,e,tt]
  unfold price rhs Coeff
  simp only [div_mul_eq_mul_div,← Finset.sum_div]
  apply (le_div_iff₀ d).mpr
  exact_mod_cast pay

end
end Extract

/- Rejection yields a concrete normalized packing for the costs
   computed by the graph program. GearoidDC / Codex. -/
namespace Extract
open H3Test H3Bits IMCounter

open OMA.S_arxiv_1812_05930 Finset
noncomputable section
variable {n : ℕ} {z : Request}

lemma scoreReal (z : Request) (v : ℕ) :
    (score (indices z).toFinset (offer z) (debts z) v : ℝ) =
      (z.1.2:ℝ) * ∑ i : Idx z, (debts z i:ℝ) * Coeff z v i := by
  unfold score Coeff offer
  rw [Nat.cast_sum, ← Finset.sum_attach (indices z).toFinset,mul_sum]
  apply sum_congr rfl
  intro i _
  push_cast
  ring

lemma targetReal (z : Request) (v : ℕ) :
    (score (indices z).toFinset (target z) (debts z) v : ℝ) =
      ∑ i : Idx z, (debts z i:ℝ) * rhs z i := by
  unfold score rhs target
  rw [Nat.cast_sum, ← Finset.sum_attach (indices z).toFinset]
  simp only [Nat.cast_mul]
  rfl

theorem packedCounter (hz : Sized z) (fail : rejects z = true)
    (vs : vertices z.1.1 = List.range n) (hn : 0 < n)
    (pos : ∀ i : Idx z, 1 ≤ ∑ v : Fin n, amount (atom z i) v) :
    ∃ C : ℝ, 0 < C ∧ Packed z n (fun i => (debts z i:ℝ)/C) := by
  have cmp := (testBound hz).2.2.2
  rw [if_pos fail] at cmp
  let load := fun v : Fin n => ∑ i : Idx z, (debts z i:ℝ)*Coeff z v i
  have cert (v : Fin n) : (z.1.2:ℝ)*load v < ∑ i : Idx z, (debts z i:ℝ)*rhs z i := by
    have le := cmp v (by rw [vs]; exact List.mem_range.mpr v.isLt)
    have h := (Nat.cast_lt (α:=ℝ)).mpr le
    rw [scoreReal,targetReal] at h
    exact h
  obtain ⟨v,hv,mx⟩ := univ.exists_max_image load ⟨⟨0,hn⟩,mem_univ _⟩
  have nn (v : Fin n) (i : Idx z) (_ : i ∈ univ) : 0 ≤ (debts z i:ℝ)*Coeff z v i :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have cp : 0 < load v := by
    by_contra! h
    have zero (i : Idx z) : (debts z i:ℝ) = 0 := by
      have g : (1:ℝ) ≤ ∑ w : Fin n, Coeff z w i := by
        unfold Coeff
        exact_mod_cast pos i
      apply le_antisymm _ (Nat.cast_nonneg _)
      calc
        _ ≤ (debts z i:ℝ) * ∑ w : Fin n, Coeff z w i := le_mul_of_one_le_right
          (Nat.cast_nonneg _) g
        _ ≤ 0 := by
          rw [mul_sum]
          apply sum_nonpos
          intro w hw
          exact (single_le_sum (nn w) (mem_univ i)).trans ((mx w hw).trans h)
    have gt := cert v
    have nonneg : 0 ≤ (z.1.2:ℝ)*load v :=
      mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (nn v))
    simp only [zero,zero_mul,sum_const_zero] at gt
    exact (not_lt.mpr nonneg) gt
  refine ⟨load v,cp,fun _ => div_nonneg (Nat.cast_nonneg _) cp.le,?_,?_⟩
  · intro j
    simp only [div_mul_eq_mul_div,← Finset.sum_div]
    exact (div_le_iff₀ cp).mpr (by rw [one_mul]; exact mx j (mem_univ _))
  · simp only [div_mul_eq_mul_div,← Finset.sum_div]
    exact (lt_div_iff₀ cp).mpr (cert v)

end
end Extract

/- GearoidDC / Codex. Private H3 extraction. -/
namespace Extract
open H3Test H3Bits IMCounter

open OMA.S_arxiv_1812_05930 Finset
open IM
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B F H U : Finset (Fin n)}
  {M N : Finset (Sym2 (Fin n))} {l t : Chosen} {i j : Fin n} {v u : VList}
noncomputable section

variable {P h d : ℕ} {a b : ℝ} {e : Arc} {r : Row}

def Tag (e : Arc) (P : ℕ) (a b : ℝ) (r : Row) : Prop :=
  r.1.1 = e ∧ b ≤ a ∧ 0 < r.2.1 ∧ r.2.1 ≤ 10*P ∧
  r.1.2.1+r.1.2.2 ≤ 40*P ∧ r.2.1 ≤ r.1.2.1+r.1.2.2 ∧
  r.2.2.1 ≤ r.1.2.1 ∧ r.2.2.1+r.2.2.2 ≤ r.1.2.2 ∧
  8*r.2.1 = 5*(2*r.2.2.1+r.2.2.2) ∧
  (a+b ≤ 1.003 → r.2.2.2 = 0 ∧
    2.5*(r.2.2.1:ℝ) ≤ r.1.2.1+(r.1.2.2:ℝ)+2.5*max 0 (a+b-1)*r.2.2.1)

lemma translates (p : 0 < P) (ha : (h:ℝ) = a*P) (hb : (d:ℝ) = b*P) :
    (d ≤ h ↔ b ≤ a) ∧ (1003*P+1 ≤ 1000*(h+d) ↔ 1.003 < a+b) ∧
    (P+1 ≤ h+d ↔ 1 < a+b) ∧ (100*h ≤ 53*P ↔ a ≤ 0.53) := by
  have pp : (0:ℝ) < P := by exact_mod_cast p
  refine ⟨?_,?_,?_,?_⟩
  · rw [← Nat.cast_le (α:=ℝ),ha,hb,mul_le_mul_iff_left₀ pp]
  · change 1003*P < 1000*(h+d) ↔ _
    rw [← Nat.cast_lt (α:=ℝ),← mul_lt_mul_iff_left₀ pp (b:=1.003)]
    push_cast
    rw [ha,hb]
    constructor <;> intro t <;> linarith
  · change P < h+d ↔ _
    rw [← Nat.cast_lt (α:=ℝ),← mul_lt_mul_iff_left₀ pp (b:=1)]
    push_cast
    rw [ha,hb,one_mul,add_mul]
  · rw [← Nat.cast_le (α:=ℝ),← mul_le_mul_iff_left₀ pp (b:=a)]
    push_cast
    rw [ha]
    constructor <;> intro t <;> linarith

set_option maxHeartbeats 800000 in
lemma tag (p : 0 < P) (ha : (h:ℝ) = a*P) (hb : (d:ℝ) = b*P)
    (m : r ∈ makeRows P h d e) : Tag e P a b r := by
  obtain ⟨ord,big,_,_⟩ := translates p ha hb
  have nn := mul_nonneg (le_max_left (0:ℝ) (a+b-1)) (Nat.cast_nonneg (α:=ℝ) P)
  simp only [makeRows,decide_eq_true_eq,Bool.and_eq_true] at m
  split at m
  next le =>
    have o := ord.mp le
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with (rfl|rfl)|m
    · simp only [Tag,o,true_and]
      refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,
        fun _ => ?_⟩
      push_cast
      linarith
    · simp only [Tag,o,true_and]
      refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,
        fun _ => ?_⟩
      push_cast
      linarith
    split at m
    next t =>
      have u := not_le.mpr (big.mp t)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl <;> simp only [Tag,o,u,false_implies,true_and,and_true] <;> omega
    split at m
    next t =>
      simp only [List.mem_singleton] at m
      subst r
      obtain ⟨_,cap⟩ := t
      simp only [Tag,o,true_and]
      refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,
        fun _ => ?_⟩
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : h ≤ P),
        Nat.cast_sub (by omega : d ≤ P),ha,hb]
      push_cast
      linarith only [mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) (a+b-1))
        (Nat.cast_nonneg (α:=ℝ) P)]
    simp at m
  simp at m

lemma atomMem (z : Request) (i : Idx z) : atom z i ∈ z.2 := by
  have h := List.mem_range.mp (List.mem_toFinset.mp i.property)
  rw [atom,List.getElem?_eq_getElem h]
  exact List.getElem_mem _

lemma hasAtom (z : Request) (m : r ∈ z.2) : ∃ i : Idx z, atom z i = r := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  refine ⟨⟨i,List.mem_toFinset.mpr (List.mem_range.mpr hi)⟩,?_⟩
  change atom z i = _
  rw [atom,List.getElem?_eq_getElem hi]
  rfl

lemma exactMul (G : SimpleGraph (Fin n)) (rv : VRep v A) (hi : i ∈ A)
    [DecidableRel G.Adj] :
    (rawStar (graphBits G,v) i.val : ℝ) =
    IM.star (inside G A) (vector G) i * denom (graphBits G) :=
  (div_eq_iff (by exact_mod_cast (denomPos (graphBits G)).ne' :
    (denom (graphBits G):ℝ) ≠ 0)).mp (rawExact G rv i hi)

lemma tagged (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (rv : VRep v A)
    (ru : VRep u B) (sub : B ⊆ A) (q : ℕ) (m : r ∈ (ask (graphBits G,v) u q).2) :
    ∃ i j, s(i,j) ∈ inside G B ∧ Tag (code i j) (denom (graphBits G))
      (IM.star (inside G A) (vector G) i) (IM.star (inside G A) (vector G) j) r := by
  obtain ⟨e,he,h⟩ := List.mem_flatMap.mp m
  obtain ⟨i,j,rfl,ij⟩ := (vertexMenu G ru).1 _ he
  obtain ⟨_,a,b⟩ := pairIn.mp ij
  exact ⟨i,j,ij,tag (denomPos _) (exactMul G rv (sub a)) (exactMul G rv (sub b)) h⟩

end
end Extract

/- GearoidDC / Codex. Private H3 extraction. -/
namespace Extract
open H3Test H3Bits IMCounter

open OMA.S_arxiv_1812_05930 Finset
open IM
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B F H U : Finset (Fin n)}
  {M N : Finset (Sym2 (Fin n))} {l t : Chosen} {i j : Fin n} {v u : VList}
noncomputable section

lemma restricted (G : SimpleGraph (Fin n)) (all : H3Test.Rep l M) (sb : M ⊆ edges G) :
    ∃ P, H3Test.Rep (greedy (graphBits G) l) P ∧ P ⊆ M ∧ inducedMatching G P ∧
    ∀ a b, G.Adj a b → s(a,b) ∈ M → ∃ e ∈ P, ∃ i ∈ e, G.Adj a i ∨ G.Adj b i := by
  let L := l
  have sub (l : Chosen) (hl : ∀ p ∈ l, p ∈ L) (s : Chosen)
      (hs : ∀ p ∈ s, p ∈ L) :
      ∀ p ∈ l.foldl (scan (graphBits G)) s, p ∈ L := by
    induction l generalizing s with
    | nil => exact hs
    | cons p l ih =>
      rw [List.foldl_cons]
      apply ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      unfold scan
      split
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|g
        · exact hl _ List.mem_cons_self
        · exact hs _ g
      · exact hs
  obtain ⟨P,rp,im,_,block⟩ := runSpec (G:=G) L (fun j hj => by
    obtain ⟨a,b,h,_⟩ := all.1 j hj
    exact ⟨a,b,h⟩) (M:=∅) (s:=[]) (by simp [H3Test.Rep]) (by simp [inducedMatching])
  have pm : P ⊆ M := by
    intro e he
    obtain ⟨a,b,rfl,g⟩ := rp.2 _ he
    obtain ⟨a',b',eq,mem⟩ := all.1 _ (sub L (fun _ z => z) [] (by simp) _ g)
    have ha : a = a' := Fin.ext (congrArg Prod.fst eq)
    have hb : b = b' := Fin.ext (congrArg Prod.snd eq)
    exact ha.symm ▸ hb.symm ▸ mem

  refine ⟨P,rp,pm,im,?_⟩
  intro a b _ m
  have cov : covered G P s(a,b) := by
    obtain ⟨i,j,e,h⟩ := all.2 _ m
    rw [e] at m ⊢
    exact block i j h (by simpa [edges] using sb m)
  obtain ⟨e,he,i,hi,j,hj,g⟩ := cov
  refine ⟨e,he,j,hj,?_⟩
  rcases Sym2.mem_iff.mp hi with rfl|rfl <;> tauto

open scoped Classical
lemma highRep (G : SimpleGraph (Fin n)) (rv : VRep v A) (ru : VRep u B) (sub : B ⊆ A) :
    VRep (highs (graphBits G,v) u) (B.filter fun i =>
      0.50075 < IM.star (inside G A) (vector G) i) := by
  apply ru.filter (filter_subset ..)
  intro i hi
  simp only [decide_eq_true_eq, mem_filter,hi,true_and]
  have p : (0:ℝ) < denom (graphBits G) := by exact_mod_cast denomPos _
  rw [← Nat.lt_iff_add_one_le,← Nat.cast_lt (α:=ℝ)]
  push_cast
  rw [exactMul G rv (sub hi)]
  constructor
  · intro h
    apply (mul_lt_mul_iff_left₀ p).mp
    linarith
  · intro h
    linarith only [mul_lt_mul_of_pos_right h p]

/- Adapted from IM.omitHigh. A maximal scan suffices. -/
theorem highSpec (hx : feasible G (vector G)) (rv : VRep v A) :
    ∃ P F, H3Test.Rep (highPairs (graphBits G,v)) P ∧ Valid G A P ∧
      VRep (residual (graphBits G,v)) F ∧ F ⊆ A ∧
      separated G F (IM.star (inside G A) (vector G)) ∧
      (∑ e ∈ inside G A, vector G e) ≤ (∑ e ∈ inside G F, vector G e) + 1334*P.card := by
  let x := vector G
  let L := IM.star (inside G A) x
  let H := A.filter fun i => 0.50075 < L i
  let N := fun i => H.filter fun j => G.Adj i j
  have few (i) (hi : i ∈ H) : (N i).card ≤ 667 := by
    have g : (N i).card * (0.0015:ℝ) ≤ 1 := by
      apply sparse hx i
      intro j hj
      obtain ⟨jh,ij⟩ := mem_filter.mp hj
      refine ⟨ij,?_⟩
      have z := starRow (A:=A) hx ij
      change L i + L j ≤ _ at z
      linarith only [z,(mem_filter.mp hi).2,(mem_filter.mp jh).2]
    have w : ((N i).card : ℝ) ≤ 667 := by linarith
    exact_mod_cast w
  have hr := highRep G rv rv (Subset.refl _)
  obtain ⟨P,rp,hP,im,block⟩ := restricted G (vertexMenu G hr) (filter_subset ..)
  let B := P.biUnion (fun e => e.toFinset.biUnion N)
  have size : B.card ≤ P.card*1334 := by
    apply card_biUnion_le_card_mul
    intro e he
    have c := (memIn.mp (hP he))
    have z := card_biUnion_le_card_mul e.toFinset N 667
      (fun i hi => few i (c.2 i (Sym2.mem_toFinset.mp hi)))
    rw [Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeFinset
      (by simpa [edges] using c.1 : e ∈ G.edgeFinset))] at z
    exact z
  let F := A \ B
  have sep : separated G F L := by
    intro a ha b hb ab
    by_contra! h
    have ah : a ∈ H := mem_filter.mpr ⟨(mem_sdiff.mp ha).1,h.1⟩
    have bh : b ∈ H := mem_filter.mpr ⟨(mem_sdiff.mp hb).1,h.2⟩
    obtain ⟨e,he,i,hi,j⟩ := block a b ab (pairIn.mpr ⟨ab,ah,bh⟩)
    have hit (u) (hu : u ∈ H) (ui : G.Adj u i) : u ∈ B :=
      mem_biUnion.mpr ⟨e,he,mem_biUnion.mpr ⟨i,Sym2.mem_toFinset.mpr hi,
        mem_filter.mpr ⟨hu,ui.symm⟩⟩⟩
    exact j.elim (fun t => (mem_sdiff.mp ha).2 (hit a ah t))
      (fun t => (mem_sdiff.mp hb).2 (hit b bh t))

  have bs : (B.card : ℝ) ≤ 1334*P.card := by
    rw [Nat.mul_comm] at size
    exact_mod_cast size
  refine ⟨P,F,rp,⟨hP.trans (monoIn (filter_subset ..)),im⟩,?_,sdiff_subset,sep,
    (lossCard hx A B).trans (add_le_add le_rfl bs)⟩
  apply rv.filter sdiff_subset
  intro i hi
  have eq : i ∈ B ↔ i ∈ H ∧ ∃ e ∈ P, ∃ j ∈ e, G.Adj i j := by
    simp only [B,N,mem_biUnion,mem_filter,Sym2.mem_toFinset]
    constructor
    · rintro ⟨e,he,j,hj,h,adj⟩
      exact ⟨h,e,he,j,hj,adj.symm⟩
    · rintro ⟨h,e,he,j,hj,adj⟩
      exact ⟨e,he,j,hj,h,adj.symm⟩
  have nt := noTouch G rp i
  simp only [mem_sdiff,hi,true_and,eq,Bool.not_eq_true',Bool.eq_false_iff,
    ne_eq,Bool.and_eq_true,hr.hasIff,not_and,not_exists]
  simp only [Bool.not_eq_true',Bool.eq_false_iff,ne_eq] at nt
  exact forall_congr' fun _ => nt
end
end Extract

/- GearoidDC / Codex. Private H3 extraction. -/
namespace Extract
open H3Test H3Bits IMCounter

open OMA.S_arxiv_1812_05930 Finset
open IM
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B F H U : Finset (Fin n)}
  {M N : Finset (Sym2 (Fin n))} {l t : Chosen} {i j : Fin n} {v u : VList}
noncomputable section

open scoped Classical
def RenewAll (G : SimpleGraph (Fin n)) (v : VList) (F : Finset (Fin n)) (L : Fin n → ℝ)
    (Q : ℝ) :=
  ∀ l ∈ prefixes (graphBits G,v), ∀ P, H3Test.Rep l P → Valid G F P → Fresh G F L Q P

lemma extremeIff (G : SimpleGraph (Fin n)) (rv : VRep v A) (hi : i ∈ A) (hj : j ∈ A) :
    extremeArc (graphBits G,v) (code i j) = true ↔
      0.82 ≤ IM.star (inside G A) (vector G) i ∧ 0.475 ≤ IM.star (inside G A) (vector G) j := by
  have p : (0:ℝ) < denom (graphBits G) := by exact_mod_cast denomPos _
  rw [extremeArc,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  simp only [code]
  rw [← Nat.cast_le (α:=ℝ),← Nat.cast_le (α:=ℝ)]
  push_cast
  rw [exactMul G rv hi,exactMul G rv hj]
  constructor
  · intro h
    constructor <;> apply (mul_le_mul_iff_left₀ p).mp <;> linarith
  · intro h
    constructor
    · linarith only [mul_le_mul_of_nonneg_right h.1 p.le]
    · linarith only [mul_le_mul_of_nonneg_right h.2 p.le]

variable {Q : ℝ}
lemma extremeSpec (rv : VRep v A) (fr : VRep (residual (graphBits G,v)) F)
    (sub : F ⊆ A) (renew : RenewAll G v F (IM.star (inside G A) (vector G)) Q) :
    HotTest G F (IM.star (inside G A) (vector G)) Q := by
  intro a b rep
  let L := IM.star (inside G A) (vector G)
  let s := (graphBits G,v)
  let T := (inside G F).filter fun e => 0.82 ≤ L (a e) ∧ 0.475 ≤ L (b e)
  have menuT : H3Test.Rep ((induced s.1 (residual s)).filter (extremeArc s)) T := by
    constructor
    · intro p hp
      obtain ⟨m,h⟩ := List.mem_filter.mp hp
      obtain ⟨i,j,rfl,ij⟩ := (vertexMenu G fr).1 _ m
      obtain ⟨_,ia,ja⟩ := pairIn.mp ij
      have g := (extremeIff G rv (sub ia) (sub ja)).mp h
      refine ⟨i,j,rfl,mem_filter.mpr ⟨ij,?_⟩⟩
      obtain ⟨e,o⟩ := rep s(i,j)
      change L (b s(i,j)) ≤ L (a s(i,j)) at o
      change 0.82 ≤ L i ∧ 0.475 ≤ L j at g
      rcases Sym2.eq_iff.mp e with ⟨u,w⟩|⟨u,w⟩ <;> rw [u,w] at o ⊢ <;> constructor <;> linarith
    · intro e he
      obtain ⟨m,h⟩ := mem_filter.mp he
      have f : s(a e,b e) ∈ inside G F := (rep e).1.symm ▸ m
      obtain ⟨g,i,j⟩ := pairIn.mp f
      refine ⟨_,_,(rep e).1.symm,List.mem_filter.mpr ⟨?_,(extremeIff G rv (sub i) (sub j)).mpr h⟩⟩
      exact List.mem_filter.mpr ⟨menu_iff.mpr ⟨_,_,rfl,g⟩,(Bool.and_eq_true _ _).mpr
        ⟨(fr.hasIff _).mpr i,(fr.hasIff _).mpr j⟩⟩
  have ts : T ⊆ inside G F := filter_subset ..
  obtain ⟨P,r,ps,im,bl⟩ := restricted G menuT (ts.trans (filter_subset ..))
  exact ⟨P,ps,im,bl,renew (extremeList s) (by simp [prefixes,s]) P r ⟨ps.trans ts,im⟩⟩
end
end Extract

/- GearoidDC / Codex. Private H3 extraction. -/
namespace Extract
open H3Test H3Bits IMCounter

open OMA.S_arxiv_1812_05930 Finset
open IM
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B F H U : Finset (Fin n)}
  {M N : Finset (Sym2 (Fin n))} {l t : Chosen} {i j : Fin n} {v u : VList}
noncomputable section

def Covers (G : SimpleGraph (Fin n)) (U H : Finset (Fin n)) :=
  ∀ j ∈ U, ∃ i ∈ H, G.Adj i j

lemma seesIff (G : SimpleGraph (Fin n)) (rv : VRep v H) (j : Fin n) :
    seesSome (graphBits G) v j.val = true ↔ ∃ i ∈ H, G.Adj i j := by
  rw [seesSome,List.any_eq_true]
  constructor
  · rintro ⟨a,ha,adj⟩
    obtain ⟨i,hi,rfl⟩ := rv.val a ha
    exact ⟨i,hi,(entry_eq ..).mp adj⟩
  · rintro ⟨i,hi,adj⟩
    exact ⟨_,rv.all i hi,(entry_eq ..).mpr adj⟩

lemma minusRep (rv : VRep v H) (i : Fin n) : VRep (minus v i.val) (H.erase i) := by
  apply rv.filter (erase_subset _ _)
  intro j hj
  simp [hj,Fin.ext_iff]

lemma coversIff (G : SimpleGraph (Fin n)) (ru : VRep u U) (rv : VRep v H) :
    (uncovered (graphBits G) u v).length = 0 ↔ Covers G U H := by
  rw [List.length_eq_zero_iff,List.eq_nil_iff_forall_not_mem]
  simp only [uncovered,List.mem_filter,Bool.not_eq_true',not_and, Bool.not_eq_false]
  constructor
  · exact fun h j hj => (seesIff G rv j).mp (h _ (ru.all j hj))
  · intro h a ha
    obtain ⟨j,hj,rfl⟩ := ru.val _ ha
    exact (seesIff G rv _).mpr (h j hj)

lemma shrinkSpec (ru : VRep u U) (l : VList) (valid : ∀ a ∈ l, a < n)
    (rv : VRep v H) (cov : Covers G U H) :
    ∃ R, VRep (l.foldl (shrink (graphBits G) u) v) R ∧ R ⊆ H ∧ Covers G U R ∧
      ∀ i ∈ R, i.val ∈ l → ¬ Covers G U (R.erase i) := by
  induction l generalizing H v with
  | nil => exact ⟨H,rv,Subset.rfl,cov,by simp⟩
  | cons a l ih =>
    let i : Fin n := ⟨a,valid _ List.mem_cons_self⟩
    have vl : ∀ a ∈ l, a < n := fun a h => valid _ (List.mem_cons_of_mem _ h)
    rw [List.foldl_cons,shrink]
    split
    next t =>
      rw [decide_eq_true_eq,coversIff G ru (minusRep rv i)] at t
      obtain ⟨R,r,s,c,h⟩ := ih vl (minusRep rv i) t
      refine ⟨R,r,s.trans (erase_subset _ _),c,fun j hj m => h j hj ?_⟩
      exact (List.mem_cons.mp m).resolve_left fun e => (mem_erase.mp (s hj)).1 (Fin.ext e)
    next t =>
      rw [decide_eq_true_eq,coversIff G ru (minusRep rv i)] at t
      obtain ⟨R,r,s,c,h⟩ := ih vl rv cov
      refine ⟨R,r,s,c,?_⟩
      intro j hj m
      rcases List.mem_cons.mp m with e|e
      · have ji : j = i := Fin.ext e
        subst j
        intro p
        apply t
        intro k hk
        obtain ⟨b,hb,g⟩ := p _ hk
        exact ⟨b,erase_subset_erase i s hb,g⟩
      · exact h j hj e

end
end Extract

/- GearoidDC / Codex. Private H3 extraction. -/
namespace Extract
open H3Test H3Bits IMCounter

open OMA.S_arxiv_1812_05930 Finset
open IM
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B F H U : Finset (Fin n)}
  {M N : Finset (Sym2 (Fin n))} {l t : Chosen} {i j : Fin n} {v u : VList}
noncomputable section

open OMA.R_arxiv_1812_05930_R1
/- Endpoint proof adapted from IM.cover, based on @ryansolves.
   Every private neighbour below is forced by the first-entry rule. -/
theorem privateSpec (ru : VRep u B) (rv : VRep v A)
    (aF : A ⊆ F) (bF : B ⊆ F)
    (apart : Disjoint A B) (left : stable G A) (right : stable G B)
    (live : ∀ j ∈ B, ∃ i ∈ A, G.Adj i j) :
    ∃ S M, H3Test.Rep (privatePairs (graphBits G) u v) M ∧
      S ⊆ A ∧ M ⊆ inside G F ∧ inducedMatching G M ∧ M.card = S.card ∧
      (∀ j ∈ B, ∃ i ∈ S, G.Adj i j) ∧
      ∀ e ∈ M, ∃ i ∈ S, ∃ j ∈ B, e = s(i,j) := by
  classical
  have valid : ∀ i ∈ v, i < n := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := rv.val _ hi
    exact j.isLt
  obtain ⟨S,repS,sub,cover,minS⟩ := shrinkSpec ru _ valid rv (G:=G) live
  let R := centers (graphBits G) u v
  let get := fun i => (uncovered (graphBits G) u (minus R i))[0]?.getD 0
  have private_nbr (a : S) : ∃ j ∈ B, G.Adj a.val j ∧
      (∀ i ∈ S, G.Adj i j → i = a.val) ∧ get a.val.val = j.val := by
    have indispensable := minS a a.property (rv.all _ (sub a.property))
    have no := mt (coversIff G ru (minusRep repS a.val)).mp indispensable
    let l := uncovered (graphBits G) u (minus R a.val.val)
    have ne : l ≠ [] := fun e => no (List.length_eq_zero_iff.mpr e)
    obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ ne
    have sel : get a.val.val ∈ l := firstMem 0 l t ht
    obtain ⟨m,h⟩ := List.mem_filter.mp sel
    obtain ⟨j,hj,e⟩ := ru.val _ m
    have unique (i) (hi : i ∈ S) (adj : G.Adj i j) : i = a.val := by
      by_contra neq
      change (!seesSome (graphBits G) (minus R a.val.val) (get a.val.val)) = true at h
      rw [e,Bool.not_eq_true'] at h
      exact Bool.false_ne_true (h.symm.trans ((seesIff G (minusRep repS a.val) j).mpr ⟨i,mem_erase.mpr ⟨neq,hi⟩,adj⟩))
    obtain ⟨i,hi,adj⟩ := cover j hj
    exact ⟨j,hj,unique i hi adj ▸ adj,unique,e⟩
  choose y yB reaches priv codeY using private_nbr
  let edge (a : S) : Sym2 (Fin n) := s(a.val,y a)
  let M := Finset.univ.image edge
  have aA (a : S) : a.val ∈ A := sub a.property
  have sep := Finset.disjoint_left.mp apart
  have inj : Function.Injective edge := by
    intro a b he
    have hb : a.val ∈ edge b := he ▸ Sym2.mem_mk_left ..
    rcases Sym2.mem_iff.mp hb with eq|eq
    · exact Subtype.ext eq
    · exact (sep (aA a) (eq ▸ yB b)).elim
  have card : M.card = S.card := by simp [M,Finset.card_image_of_injective _ inj]
  have induced : inducedMatching G M := by
    apply induced_iff_endpoints.mpr
    constructor
    · intro e he
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
      simpa [edge,edges] using reaches a
    · intro e he f hf u ue v vf adj
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hf
      apply congrArg edge
      apply Subtype.ext
      rcases Sym2.mem_iff.mp ue with rfl|rfl <;> rcases Sym2.mem_iff.mp vf with rfl|rfl
      · exact (left _ (aA a) _ (aA b) adj).elim
      · exact priv b a.val a.property adj
      · exact (priv a b.val b.property adj.symm).symm
      · exact (right _ (yB a) _ (yB b) adj).elim
  refine ⟨S,M,?_,sub,?_,induced,card,cover,?_⟩
  · change H3Test.Rep (R.map fun i => (i,get i)) M
    constructor
    · intro p hp
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
      obtain ⟨i,hi,rfl⟩ := repS.val _ ha
      let k : S := ⟨i,hi⟩
      exact ⟨i,y k,Prod.ext rfl (codeY k),mem_image.mpr ⟨k,mem_univ _,rfl⟩⟩
    · intro e he
      obtain ⟨a,_,rfl⟩ := mem_image.mp he
      exact ⟨a,y a,rfl,List.mem_map.mpr ⟨_,repS.all _ a.property,Prod.ext rfl (codeY a)⟩⟩
  · intro e he
    obtain ⟨a,_,rfl⟩ := mem_image.mp he
    exact pairIn.mpr ⟨reaches a,aF (aA a),bF (yB a)⟩
  · intro e he
    obtain ⟨a,_,rfl⟩ := mem_image.mp he
    exact ⟨a,a.property,y a,yB a,rfl⟩
end
end Extract

/- GearoidDC / Codex. Private H3 extraction. -/
namespace Extract
open H3Test H3Bits IMCounter

open OMA.S_arxiv_1812_05930 Finset
open IM
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B F H U : Finset (Fin n)}
  {M N : Finset (Sym2 (Fin n))} {l t : Chosen} {i j : Fin n} {v u : VList}
noncomputable section

open scoped Classical
variable {Q : ℝ} {b : ℕ}

lemma priceOrder (z : Request) (i j : Fin n) :
    num z i ≤ num z j ↔ price z i ≤ price z j := by
  have p : (0:ℝ) < den z := by exact_mod_cast denPos _
  rw [price,price,div_le_div_iff_of_pos_right p,Nat.cast_le]

set_option maxHeartbeats 600000 in
lemma cutSpec (rv : VRep v A) (fr : VRep (residual (graphBits G,v)) F)
    (sub : F ⊆ A) (sep : separated G F (IM.star (inside G A) (vector G)))
    (renew : RenewAll G v F (IM.star (inside G A) (vector G)) Q)
    (mb : b ∈ trials (graphBits G))
    (init : priceOn G F (IM.star (inside G A) (vector G))
      (price (initialPrice (graphBits G,v) b))) :
    CutTests G F (IM.star (inside G A) (vector G))
      (price (initialPrice (graphBits G,v) b)) Q := by
  intro z _ zl
  let L := IM.star (inside G A) (vector G)
  let s := (graphBits G,v)
  let t := initialPrice s b
  let p := fun i : Fin n => price t i
  let H := F.filter fun i => 0.50075 < L i
  let U := F.filter fun i => 4*p i < z ∧ ∃ j ∈ H, G.Adj j i
  have st : stable G H := highStable sep
  have apart : Disjoint H U := by
    apply disjoint_left.mpr
    intro i hi ui
    obtain ⟨j,hj,adj⟩ := (mem_filter.mp ui).2.2
    exact st j hj i hi adj
  have su : stable G U := by
    intro i hi j hj adj
    obtain ⟨ia,pi,_⟩ := mem_filter.mp hi
    obtain ⟨ja,pj,_⟩ := mem_filter.mp hj
    have d : 1.25 ≤ p i + 1.5*p j := asym init ia ja adj
    linarith only [d,pi,pj,zl]
  rcases U.eq_empty_or_nonempty with emp|ne
  · have im : inducedMatching G ∅ := by simp [inducedMatching]
    exact ⟨∅,∅,empty_subset _,empty_subset _,im,rfl,
      fun j hj => False.elim (notMem_empty j (emp ▸ (show j ∈ U from hj))),
      by simp,renew [] (by simp [prefixes]) _ (by simp [H3Test.Rep]) ⟨empty_subset _,im⟩⟩
  obtain ⟨i,hi,top⟩ := U.exists_max_image p ne
  have hr := highRep G rv fr sub
  have ur : VRep (cheaper s t i.val) U := by
    apply fr.filter (filter_subset ..)
    intro j hj
    simp only [Bool.and_eq_true,decide_eq_true_eq,priceOrder t j i]
    constructor
    · rintro ⟨m,g⟩
      change p j ≤ p i at m
      exact mem_filter.mpr ⟨hj,by linarith only [m,(mem_filter.mp hi).2.1],(seesIff G hr j).mp g⟩
    · intro h
      exact ⟨top j h,(seesIff G hr j).mpr (mem_filter.mp h).2.2⟩
  obtain ⟨R,P,rep,rh,pA,im,sz,cov,ends⟩ := privateSpec (F:=F) ur hr
    (filter_subset ..) (filter_subset ..) apart st su (fun i hi => (mem_filter.mp hi).2.2)
  have m : cutList s t i.val ∈ prefixes s := by
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨b,mb,List.mem_map.mpr
      ⟨i.val,(allV G).all i (mem_univ _),rfl⟩⟩
  exact ⟨R,P,rh,pA,im,sz,cov,ends,renew _ m P rep ⟨pA,im⟩⟩
end
end Extract

/- GearoidDC / Codex. Private H3 extraction. -/
namespace Extract
open H3Test H3Bits IMCounter

open OMA.S_arxiv_1812_05930 Finset
open IM
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B F H U : Finset (Fin n)}
  {M N : Finset (Sym2 (Fin n))} {l t : Chosen} {i j : Fin n} {v u : VList}
noncomputable section

open scoped Classical
def Towers (B : Finset (Fin n)) (L : Fin n → ℝ) (k : ℕ) :=
  B.filter fun i => 2006 < 2000*L i + 3*((k:ℝ)+1)
def Slice (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) (M : Finset (Sym2 (Fin n)))
    (L : Fin n → ℝ) (k : ℕ) := (free G B M).filter fun j =>
  (3*(k:ℝ) < 2000*L j ∧ 2000*L j ≤ 3*((k:ℝ)+1)) ∧ ∃ i ∈ Towers B L k, G.Adj i j

lemma towerRep (G : SimpleGraph (Fin n)) (rv : VRep v A) (ru : VRep u B)
    (sub : B ⊆ A) (k : ℕ) :
    VRep (tall (graphBits G,v) u k) (Towers B (IM.star (inside G A) (vector G)) k) := by
  apply ru.filter (filter_subset ..)
  intro i hi
  simp only [decide_eq_true_eq, Towers,mem_filter,hi,true_and]
  have p : (0:ℝ) < denom (graphBits G) := by exact_mod_cast denomPos _
  rw [← Nat.lt_iff_add_one_le,← Nat.cast_lt (α:=ℝ)]
  push_cast
  rw [exactMul G rv (sub hi)]
  constructor
  · intro h
    apply (mul_lt_mul_iff_left₀ p).mp
    linarith
  · intro h
    linarith only [mul_lt_mul_of_pos_right h p]

lemma sliceRep (G : SimpleGraph (Fin n)) (rv : VRep v A) (ru : VRep u B)
    (sub : B ⊆ A) (m : H3Test.Rep l M) (k : ℕ) :
    VRep (binLows (graphBits G,v) u l k) (Slice G B M (IM.star (inside G A) (vector G)) k) := by
  apply (aliveRep G ru m).filter (filter_subset ..)
  intro j hj
  simp only [band,Bool.and_eq_true,decide_eq_true_eq,seesIff G (towerRep G rv ru sub k),
    Slice,mem_filter,hj,true_and]
  apply and_congr_left'
  have p : (0:ℝ) < denom (graphBits G) := by exact_mod_cast denomPos _
  rw [← Nat.lt_iff_add_one_le,← Nat.cast_lt (α:=ℝ),← Nat.cast_le (α:=ℝ)]
  push_cast
  rw [exactMul G rv (sub (memFree.mp hj).1)]
  constructor
  · intro h
    constructor
    · apply (mul_lt_mul_iff_left₀ p).mp
      linarith
    · apply (mul_le_mul_iff_left₀ p).mp
      linarith
  · intro h
    constructor
    · linarith only [mul_lt_mul_of_pos_right h.1 p]
    · linarith only [mul_le_mul_of_nonneg_right h.2 p.le]

lemma sliceBound (hx : feasible G (vector G)) (rv : VRep v A) (ru : VRep u B)
    (sub : B ⊆ A) (sep : separated G B (IM.star (inside G A) (vector G)))
    (m : H3Test.Rep l M) (bl : Blocks G B M) {k K : ℕ} (hk : k < 334)
    (cap : ∀ P, H3Test.Rep (binMatch (graphBits G,v) u l k) P → Valid G B P → P.card ≤ K) :
    (Slice G B M (IM.star (inside G A) (vector G)) k).card ≤ 667*K := by
  let L := IM.star (inside G A) (vector G)
  let T := Slice G B M L k
  let H := Towers B L k
  have ts : T ⊆ B := fun _ h => (memFree.mp (mem_filter.mp h).1).1
  have hi (i) (h : i ∈ H) : 0.50075 < L i := by
    have le : (k:ℝ) ≤ 333 := by exact_mod_cast (show k ≤ 333 by omega)
    linarith only [le,(mem_filter.mp h).2]
  have st : stable G H := by
    intro i a j b ij
    exact (sep i (mem_filter.mp a).1 j (mem_filter.mp b).1 ij).elim
      (not_le.mpr (hi i a)) (not_le.mpr (hi j b))
  have live : ∀ j ∈ T, ∃ i ∈ H, G.Adj i j := fun _ h => (mem_filter.mp h).2.2
  have dis : Disjoint H T := by
    apply disjoint_left.mpr
    intro i a b
    obtain ⟨j,hj,g⟩ := live i b
    exact st _ hj _ a g
  obtain ⟨S,P,r,sh,pf,im,eq,cov,_⟩ := privateSpec (sliceRep G rv ru sub m k)
    (towerRep G rv ru sub k) (filter_subset ..) ts dis st
    (fun i a j b => stableFree bl i (mem_filter.mp a).1 j (mem_filter.mp b).1) live
  let U := fun i => T.filter fun j => G.Adj i j
  have coverT : T ⊆ S.biUnion U := by
    intro j hj
    obtain ⟨i,h,g⟩ := cov j hj
    exact mem_biUnion.mpr ⟨i,h,mem_filter.mpr ⟨hj,g⟩⟩
  have bound (i) (a : i ∈ S) : (U i).card ≤ 667 := by
    have j : (U i).card*(0.0015:ℝ) ≤ 1 := by
      apply sparse hx i
      intro w hw
      obtain ⟨wt,iw⟩ := mem_filter.mp hw
      have h := starRow (A:=A) hx iw
      change L i + L w ≤ _ at h
      exact ⟨iw,by linarith only [h,(mem_filter.mp (sh a)).2,(mem_filter.mp wt).2.1.1]⟩
    exact_mod_cast (show ((U i).card : ℝ) ≤ 667 by linarith)
  have sk : S.card ≤ K := eq ▸ cap P r ⟨pf,im⟩
  rw [Nat.mul_comm]
  exact (card_le_card coverT).trans ((card_biUnion_le_card_mul _ _ _ bound).trans
    (Nat.mul_le_mul_right _ sk))
end
end Extract

/- GearoidDC / Codex. Private H3 extraction. -/
namespace Extract
open H3Test H3Bits IMCounter

open OMA.S_arxiv_1812_05930 Finset
open IM
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B F H U : Finset (Fin n)}
  {M N : Finset (Sym2 (Fin n))} {l t : Chosen} {i j : Fin n} {v u : VList}
noncomputable section

def scaled (i j : Fin n) (r : Row) (y : ℝ) : Flow n :=
  ⟨i,j,y*r.1.2.1,y*r.1.2.2,y*r.2.2.1,y*r.2.2.2⟩

variable {L : Fin n → ℝ} {y : ℝ} {r : Row} {P : ℕ}

lemma scaledGood (m : s(i,j) ∈ inside G B) (t : Tag (code i j) P (L i) (L j) r)
    (yn : 0 ≤ y) : (scaled i j r y).good G B L ∧
    y*r.2.1 = (5/8:ℝ)*(2*(scaled i j r y).z+(scaled i j r y).f) ∧
    ∀ a : Fin n, (scaled i j r y).atV a = y*amount r a := by
  obtain ⟨e,o,_,_,_,_,u,v,b,h⟩ := t
  refine ⟨⟨m,o,by dsimp [scaled]; positivity,by dsimp [scaled]; positivity,
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr u) yn,?_,?_⟩,?_,?_⟩
  · dsimp [scaled]
    rw [← mul_add,← Nat.cast_add]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr v) yn
  · intro l
    obtain ⟨z,a⟩ := h l
    simp only [scaled,z,Nat.cast_zero,mul_zero,true_and]
    linarith only [mul_le_mul_of_nonneg_left a yn]
  · have a := congrArg (Nat.cast (R:=ℝ)) b
    push_cast at a
    dsimp [scaled]
    linarith only [congrArg (fun x => y*x) a]
  · intro a
    simp [Flow.atV,scaled,amount,e,code,← Fin.ext_iff,mul_add,mul_ite,eq_comm]

lemma scaledFee (G : SimpleGraph (Fin n)) (e : r.1.1 = code i j)
    {a b : Fin n} (ab : G.Adj a b) (y : ℝ) :
    fee G s(a,b) (scaled i j r y) = y * feePart (graphBits G) (code a b) r := by
  classical
  have t : s(a,b).toFinset = {a,b} := by ext; simp
  have c : clash (graphBits G) (code i j) (code a b) = true ↔ cross G s(i,j) s(a,b) :=
    clash_eq ..
  simp only [fee,scaled,feePart,e,visit,t,sum_insert (by simpa using ab.ne : a ∉ ({b} : Finset _)),
    sum_singleton,c]
  simp only [code,entry_eq]
  push_cast
  simp only [mul_add,mul_ite,mul_zero]
  by_cases ja : G.Adj j a <;> by_cases jb : G.Adj j b <;> simp [ja,jb] <;> ring!

lemma feeTotal (G : SimpleGraph (Fin n)) (z : Request) (x : z.1.1 = graphBits G)
    (I J : Idx z → Fin n) (eq : ∀ k : Idx z, (atom z k).1.1 = code (I k) (J k))
    {C : ℝ} (cp : 0 < C) {a b : Fin n} (ab : G.Adj a b) :
    (rawFee z (code a b):ℝ) = C * ∑ k : Idx z, fee G s(a,b)
      (scaled (I k) (J k) (atom z k) ((debts z k:ℝ)/C)) := by
  unfold rawFee
  rw [← List.sum_toFinset _ (show (indices z).Nodup from List.nodup_range),
    Nat.cast_sum,← sum_attach,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [scaledFee G (eq k) ab,Nat.cast_mul,x,← mul_assoc,mul_div_cancel₀ _ cp.ne']

end
end Extract

/- GearoidDC / Codex. Private H3 extraction. -/
namespace Extract
open H3Test H3Bits IMCounter

open OMA.S_arxiv_1812_05930 Finset
open IM
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B F H U : Finset (Fin n)}
  {M N : Finset (Sym2 (Fin n))} {l t : Chosen} {i j : Fin n} {v u : VList}
noncomputable section

lemma entriesSize (x : Bits) (v u : VList) (q : ℕ) :
    (ask (x,v) u q).2.length ≤ 4*(induced x u).length := by
  unfold ask
  dsimp only
  induction induced x u with
  | nil => simp
  | cons e l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    unfold makeRows at ih ⊢
    split_ifs <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega

lemma scaleSize {L : ℕ} (h : 4 ≤ L) :
    (L+1)*40*((L+1)^5+(L+1)^4) ≤ (L+1)^10 := by
  have a : (L+1)^4 ≤ (L+1)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have b : 80 ≤ (L+1)^4 := le_trans (by decide : 80 ≤ 5^4)
    (Nat.pow_le_pow_left (by omega) _)
  calc
    _ ≤ (L+1)*40*((L+1)^5+(L+1)^5) := by gcongr
    _ = 80*(L+1)^6 := by ring
    _ ≤ (L+1)^4*(L+1)^6 := by gcongr
    _ = _ := by ring

lemma totalAmount {r : Row} (eq : r.1.1 = code i j) :
    (∑ k : Fin n, amount r k) = r.1.2.1 + r.1.2.2 := by
  simp [amount,eq,code,← Fin.ext_iff,sum_add_distrib]

variable {q : ℕ}
set_option maxHeartbeats 600000 in
lemma requestSize (G : SimpleGraph (Fin n)) (hn : 2 ≤ n) (rv : VRep v A)
    (ru : VRep u B) (sub : B ⊆ A) (b : q ≤ (graphBits G).length) :
    Sized (ask (graphBits G,v) u q) ∧
    ∀ i : Idx (ask (graphBits G,v) u q),
      1 ≤ ∑ j : Fin n, amount (atom (ask (graphBits G,v) u q) i) j := by
  classical
  let x := graphBits G
  let z := ask (x,v) u q
  have sm : (x.length+1)*(40*denom x) ≤ (x.length+1)^10 := by
    rw [← mul_assoc]
    exact scaleSize (by unfold x; rw [graphLength]; nlinarith)
  have f (i : Idx z) := tagged G rv ru sub q (atomMem z i)
  refine ⟨⟨?_,?_⟩,?_⟩
  · have l := menu_le G
    rw [List.toFinset_card_of_nodup (nodupMenu _)] at l
    apply (entriesSize x v u q).trans
    have le : (induced x u).length ≤ x.length := (List.length_filter_le _ _).trans l
    change 4*(induced x u).length ≤ (x.length+1)^2
    have g : 4 ≤ x.length := by unfold x; rw [graphLength]; nlinarith
    nlinarith
  · intro i hi j _
    obtain ⟨a,c,_,_,_,_,t,h,_⟩ := f ⟨i,hi⟩
    change (atom z i).2.1 ≤ 10*denom x at t
    change (atom z i).1.2.1+(atom z i).1.2.2 ≤ 40*denom x at h
    change (atom z i).2.1 ≤ _ ∧ q * amount (atom z i) j ≤ _
    constructor
    · exact le_trans (by omega : (atom z i).2.1 ≤ 40*denom x)
        ((Nat.le_mul_of_pos_left _ (Nat.succ_pos x.length)).trans sm)
    · apply le_trans _ sm
      apply Nat.mul_le_mul (Nat.le_succ_of_le b)
      unfold amount
      split_ifs <;> omega
  · intro k
    obtain ⟨a,c,_,eq,_,pos,_,_,le,_⟩ := f k
    change 1 ≤ ∑ j : Fin n, amount (atom z k) j
    rw [totalAmount eq]
    exact Nat.le_trans pos le

end
end Extract

/- GearoidDC / Codex. Private H3 extraction. -/
namespace Extract
open H3Test H3Bits IMCounter

open OMA.S_arxiv_1812_05930 Finset
open IM
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B F H U : Finset (Fin n)}
  {M N : Finset (Sym2 (Fin n))} {l t : Chosen} {i j : Fin n} {v u : VList}
noncomputable section

lemma priced {P h d : ℕ} {a b U V : ℝ} {e : Arc}
    (p : 0 < P) (ha : (h:ℝ) = a*P) (hb : (d:ℝ) = b*P)
    (ord : b ≤ a) (un : 0 ≤ U) (vn : 0 ≤ V)
    (pay : ∀ r ∈ makeRows P h d e, (r.2.1:ℝ) ≤ U*r.1.2.1+V*r.1.2.2) :
    rows a b U V := by
  obtain ⟨le,big,gt,lo⟩ := translates p ha hb
  have pp : (0:ℝ) < P := by exact_mod_cast p
  simp only [makeRows,decide_eq_true_eq,Bool.and_eq_true,le.mpr ord,if_true,
    List.forall_mem_append,List.forall_mem_cons,List.forall_mem_nil,and_true] at pay
  obtain ⟨⟨x,y⟩,more⟩ := pay
  push_cast at x y
  refine ⟨un,vn,?_,?_,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ pp).mp
    linarith only [x]
  · apply (mul_le_mul_iff_left₀ pp).mp
    linarith only [y]
  · intro l
    rw [if_pos (big.mpr l)] at more
    simp only [List.forall_mem_cons,List.forall_mem_nil,and_true] at more
    obtain ⟨v,w⟩ := more
    push_cast at v w
    constructor <;> apply (mul_le_mul_iff_left₀ pp).mp <;> linarith
  · intro sm l c
    have low := lo.mpr c
    rw [if_neg (mt big.mp (not_lt.mpr sm)),if_pos ⟨gt.mpr l,low⟩] at more
    simp only [List.forall_mem_cons,List.forall_mem_nil,and_true] at more
    have o := le.mpr ord
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : h ≤ P),
      Nat.cast_sub (by omega : d ≤ P),ha,hb] at more
    push_cast at more
    have t : 2 ≤ U*(4-4*a)+V*(4-4*b) := by
      apply (mul_le_mul_iff_left₀ pp).mp
      linarith only [more]
    apply t.trans
    exact add_le_add (mul_le_mul_of_nonneg_left (tangent (by linarith : 0 < a)
      (by norm_num) (by norm_num)) un) (mul_le_mul_of_nonneg_left
      (tangent (by linarith : 0 < b) (by norm_num) (by norm_num)) vn)

lemma atCharge {r : Row} (eq : r.1.1 = code i j) (p : Fin n → ℝ) :
    (∑ k : Fin n, p k * amount r k) = p i*r.1.2.1 + p j*r.1.2.2 := by
  simp [amount,eq,code,← Fin.ext_iff,mul_add,mul_ite,sum_add_distrib]

lemma graphCover (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (rv : VRep v A) (ru : VRep u B) (sub : B ⊆ A) (q : ℕ) {p : Fin n → ℝ}
    (c : Covered (ask (graphBits G,v) u q) n p) :
    priceOn G B (IM.star (inside G A) (vector G)) p := by
  refine ⟨c.1,?_⟩
  intro i hi j hj adj ord
  have e : code i j ∈ induced (graphBits G) u :=
    List.mem_filter.mpr ⟨menu_iff.mpr ⟨i,j,rfl,adj⟩,(Bool.and_eq_true _ _).mpr
      ⟨(ru.hasIff _).mpr hi,(ru.hasIff _).mpr hj⟩⟩
  apply priced (e:=code i j) (denomPos _) (exactMul G rv (sub hi)) (exactMul G rv (sub hj))
    ord (c.1 _) (c.1 _)
  intro r m
  have eq := (tag (denomPos _) (exactMul G rv (sub hi)) (exactMul G rv (sub hj)) m).1
  obtain ⟨k,hk⟩ := hasAtom (r:=r) (ask (graphBits G,v) u q)
    (List.mem_flatMap.mpr ⟨_,e,m⟩)
  have pay := c.2.2 k
  unfold rhs Coeff at pay
  rw [hk,atCharge eq] at pay
  exact pay

end
end Extract

/- GearoidDC / Codex. Private H3 extraction. -/
namespace Extract
open H3Test H3Bits IMCounter

open OMA.S_arxiv_1812_05930 Finset
open IM
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B F H U : Finset (Fin n)}
  {M N : Finset (Sym2 (Fin n))} {l t : Chosen} {i j : Fin n} {v u : VList}
noncomputable section

def Winner (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) (L : Fin n → ℝ)
    (q : ℕ) (l : Chosen) : Prop :=
  ∃ M, H3Test.Rep l M ∧ Valid G B M ∧ Blocks G B M ∧
  ∀ k : ℕ, M.card ≤ k → (missed G B M L).card ≤ 222778*k →
    (q:ℝ) < (1.25*degreeBound G + 418000)*k

lemma recover {z : Request} (x : z.1.1 = graphBits G)
    (wit : LocalWitness G (vector G)) (hx : feasible G (vector G)) (ru : VRep u B) (sub : B ⊆ A)
    (sep : separated G B (IM.star (inside G A) (vector G)))
    (f : ∀ t : Idx z, ∃ i j, s(i,j) ∈ inside G B ∧ Tag (code i j) (denom (graphBits G))
      (IM.star (inside G A) (vector G) i) (IM.star (inside G A) (vector G) j) (atom z t))
    {C : ℝ} (cp : 0 < C) (pack : Packed z n (fun t => (debts z t:ℝ)/C)) :
    Winner G B (IM.star (inside G A) (vector G)) z.1.2 (improve z u) := by
  classical
  choose I J m t using f
  let r := fun a => scaled (I a) (J a) (atom z a) ((debts z a:ℝ)/C)
  have res (a) := scaledGood (L:=IM.star (inside G A) (vector G)) (m a) (t a) (pack.1 a)
  have eq {i j : Fin n} (ij : G.Adj i j) := feeTotal G z x I J (fun a => (t a).1) cp ij
  let w := fun e : Sym2 (Fin n) => (rawFee z (enc e):ℚ)
  have cost (e) (he : e ∈ inside G B) :
      (w e:ℝ) = C * ∑ a, fee G e (r a) := by
    obtain ⟨i,j,h,b⟩ := rep e
    unfold w
    rw [h,b,Rat.cast_natCast]
    rw [b] at he
    exact eq (pairIn.mp he).1
  have repw : Costs G B (rawFee z) w := by
    intro i j ij
    have q := (eq (pairIn.mp ij).1).trans (cost _ ij).symm
    exact_mod_cast q
  obtain ⟨M,repr,g⟩ := searchSpec (vertexMenu G ru) repw
  refine ⟨M,by unfold improve; rw [x]; exact repr,g.ok,g.blocks,?_⟩
  intro k sz few
  have fit (i) : (∑ a, (r a).atV i) ≤ 1 := by
    unfold r
    simp only [fun a => (res a).2.2 i]
    exact pack.2.1 i
  have least (e) (he : e ∈ M) (d) (hd : d ∈ inside G (free G B (M.erase e))) :
      (∑ a, fee G e (r a)) ≤ ∑ a, fee G d (r a) := by
    apply (mul_le_mul_iff_right₀ cp).mp
    rw [← cost _ (g.ok.1 he),← cost _ (inFree.mp hd).1]
    exact_mod_cast g.cheapest e he d hd
  apply lt_of_lt_of_le _ (terminalBound (r:=r) wit hx A sub sep g.ok.1 g.ok.2
    g.blocks g.privateOne (fun a => (res a).1) fit least sz few)
  apply pack.2.2.trans_le
  rw [mul_sum]
  exact sum_le_sum fun a _ => (res a).2.1.le

theorem dichotomy (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) (wit : LocalWitness G (vector G)) (hx : feasible G (vector G)) (rv : VRep v A) (ru : VRep u B)
    (sub : B ⊆ A) (sep : separated G B (IM.star (inside G A) (vector G)))
    {q : ℕ} (b : q ≤ (graphBits G).length) :
    let z := ask (graphBits G,v) u q
    (priceOn G B (IM.star (inside G A) (vector G)) (price z) ∧ (∑ i : Fin n, price z i) ≤ (q:ℝ)+1) ∨
    (rejects z = true ∧ Winner G B (IM.star (inside G A) (vector G)) q (improve z u)) := by
  intro z
  obtain ⟨sz,pos⟩ := requestSize G hn rv ru sub b
  have vs : vertices z.1.1 = List.range n := by
    change vertices (graphBits G) = _
    rw [vertices_eq,finRange_map_val_mo]
  cases h : rejects z with
  | false =>
    have len : n ≤ z.1.1.length+1 := by
      change n ≤ (graphBits G).length+1
      rw [graphLength]
      nlinarith
    have c := coveredCounter sz h vs len pos
    exact Or.inl ⟨graphCover G rv ru sub q c,c.2.1⟩
  | true =>
    obtain ⟨C,cp,pack⟩ := packedCounter sz h vs (by omega) pos
    exact Or.inr ⟨rfl,recover (z:=z) rfl wit hx ru sub sep
      (fun a => tagged G rv ru sub q (atomMem z a)) cp pack⟩

end
end Extract

/- GearoidDC / Codex. Private H3 extraction. -/
namespace Extract
open H3Test H3Bits IMCounter

open OMA.S_arxiv_1812_05930 Finset
open IM
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B F H U : Finset (Fin n)}
  {M N : Finset (Sym2 (Fin n))} {l t : Chosen} {i j : Fin n} {v u : VList}
noncomputable section

open scoped Classical
lemma missedBound (hx : feasible G (vector G)) (rv : VRep v A) (ru : VRep u B)
    (sub : B ⊆ A) (sep : separated G B (IM.star (inside G A) (vector G)))
    (m : H3Test.Rep l M) (bl : Blocks G B M) {K : ℕ}
    (cap : ∀ k < 334, ∀ P, H3Test.Rep (binMatch (graphBits G,v) u l k) P →
      Valid G B P → P.card ≤ K) :
    (missed G B M (IM.star (inside G A) (vector G))).card ≤ 222778*K := by
  let L := IM.star (inside G A) (vector G)
  have bin (a : ℝ) (p : 0 < a) (k : ℕ) (u : a ≤ 3*k) :
      ∃ j < k, 3*(j:ℝ) < a ∧ a ≤ 3*((j:ℝ)+1) := by
    induction k with
    | zero => norm_num at u; linarith
    | succ k ih =>
      rw [Nat.cast_succ] at u
      rcases lt_or_ge (3*(k:ℝ)) a with h|h
      · exact ⟨k,by omega,h,u⟩
      obtain ⟨j,hj,g⟩ := ih h
      exact ⟨j,by omega,g⟩
  have union : missed G B M L ⊆ (range 334).biUnion (Slice G B M L) := by
    intro j h
    obtain ⟨f,jb,i,ib,ij,hi,big⟩ := mem_filter.mp h
    have low := (sep i ib j jb ij).resolve_left (not_le.mpr hi)
    have one : L i ≤ 1 := starOne hx i
    obtain ⟨k,hk,p,d⟩ := bin (2000*L j) (by linarith only [one,big]) 334
      (by norm_num; linarith only [low])
    exact mem_biUnion.mpr ⟨k,mem_range.mpr hk,mem_filter.mpr ⟨f,⟨p,d⟩,i,
      mem_filter.mpr ⟨ib,by linarith only [big,d]⟩,ij⟩⟩
  apply (card_le_card union).trans
  apply le_trans (card_biUnion_le_card_mul _ _ (667*K)
    (fun k hk => sliceBound hx rv ru sub sep m bl (mem_range.mp hk) (cap _ (mem_range.mp hk))))
  rw [card_range,← Nat.mul_assoc]

def Dominates (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) (p : List Chosen) (K : ℕ) :=
  ∀ l ∈ p, ∀ P, H3Test.Rep l P → Valid G B P → P.card ≤ K

theorem earned (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 2 ≤ n) (wit : LocalWitness G (vector G)) (hx : feasible G (vector G)) (rv : VRep v A) (ru : VRep u B)
    (sub : B ⊆ A) (sep : separated G B (IM.star (inside G A) (vector G)))
    {q K : ℕ} (b : q ≤ (graphBits G).length)
    (above : (1.25*degreeBound G + 418000 : ℝ)*K ≤ q)
    (cap : Dominates G B ((failed (graphBits G,v) u).flatMap (recovery (graphBits G,v) u)) K) :
    let z := ask (graphBits G,v) u q
    priceOn G B (IM.star (inside G A) (vector G)) (price z) ∧ (∑ i : Fin n, price z i) ≤ (q:ℝ)+1 := by
  rcases dichotomy G hn wit hx rv ru sub sep b with yes|⟨no,M,m,ok,bl,gt⟩
  · exact yes
  let s := (graphBits G,v)
  let z := ask s u q
  have mem : z ∈ failed s u := List.mem_filter.mpr ⟨List.mem_map.mpr
    ⟨q,List.mem_range.mpr (Nat.lt_succ_iff.mpr b),rfl⟩,no⟩
  have sz := cap _ (List.mem_flatMap.mpr ⟨z,mem,List.mem_cons_self⟩) M m ok
  exfalso
  apply not_lt.mpr above (gt K sz _)
  apply missedBound hx rv ru sub sep m bl
  intro k hk
  exact cap _ (List.mem_flatMap.mpr ⟨z,mem,List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩)⟩)
end
end Extract

/- GearoidDC / Codex. Private H3 extraction. -/
namespace Extract
open H3Test H3Bits IMCounter

open OMA.S_arxiv_1812_05930 Finset
open IM
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B F H U : Finset (Fin n)}
  {M N : Finset (Sym2 (Fin n))} {l t : Chosen} {i j : Fin n} {v u : VList}
noncomputable section

def rateK (G : SimpleGraph (Fin n)) := 1.25*(degreeBound G:ℝ)+418000
lemma appendRep (r : H3Test.Rep l M) (s : H3Test.Rep t N) :
    H3Test.Rep (l++t) (M ∪ N) := by
  constructor
  · intro p hp
    rcases List.mem_append.mp hp with g|g
    · obtain ⟨i,j,h,b⟩ := r.1 _ g
      exact ⟨i,j,h,mem_union_left _ b⟩
    · obtain ⟨i,j,h,b⟩ := s.1 _ g
      exact ⟨i,j,h,mem_union_right _ b⟩
  · intro e he
    rcases mem_union.mp he with g|g
    · obtain ⟨i,j,h,b⟩ := r.2 _ g
      exact ⟨i,j,h,List.mem_append.mpr (.inl b)⟩
    · obtain ⟨i,j,h,b⟩ := s.2 _ g
      exact ⟨i,j,h,List.mem_append.mpr (.inr b)⟩

lemma wtSmall (hx : feasible G (vector G)) (hn : 2 ≤ n) (F : Finset (Fin n)) :
    2 * (∑ e ∈ inside G F, vector G e) ≤ ((graphBits G).length:ℝ) := by
  have empty : inside G (F \ univ) = ∅ := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b => simp [pairIn]
  have h := lossCard hx F univ
  rw [empty,sum_empty,zero_add,card_univ,Fintype.card_fin] at h
  rw [graphLength,Nat.cast_mul]
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

variable {K : ℕ}

lemma prefixPrice (hn : 2 ≤ n) (wit : LocalWitness G (vector G)) (hx : feasible G (vector G)) (rv : VRep v A)
    (fr : VRep (residual (graphBits G,v)) F)
    (sub : F ⊆ A) (sep : separated G F (IM.star (inside G A) (vector G)))
    (small : rateK G*K+2 < 2*(∑ e ∈ inside G F, vector G e))
    (cap : Dominates G F ((prefixes (graphBits G,v)).flatMap (plans (graphBits G,v))) K)
    (mem : l ∈ prefixes (graphBits G,v)) (m : H3Test.Rep l M) (val : Valid G F M) :
    ∃ b ∈ trials (graphBits G),
      let z := ask (graphBits G,v) (alive (graphBits G) (residual (graphBits G,v)) l) b
      priceOn G (free G F M) (IM.star (inside G A) (vector G)) (price z) ∧
        (∑ i : Fin n, price z i) + 1.25*degreeBound G*M.card + 500*M.card ≤ rateK G*K+2 := by
  classical
  let s := (graphBits G,v)
  let J := alive (graphBits G) (residual s) l
  let k := K - M.card
  have mk := cap l (List.mem_flatMap.mpr ⟨l,mem,List.mem_cons_self⟩) M m val
  have eq : (k:ℝ) + M.card = K := by exact_mod_cast Nat.sub_add_cancel mk
  have r : 0 ≤ rateK G := by unfold rateK; positivity
  have bound : rateK G*k ≤ ((graphBits G).length:ℝ) := by
    apply le_trans _ (wtSmall hx hn F)
    have le : (k:ℝ) ≤ K := by linarith [Nat.cast_nonneg (α:=ℝ) M.card]
    linarith only [mul_le_mul_of_nonneg_left le r,small]
  let b := ⌈rateK G*k⌉₊
  have len : b ≤ (graphBits G).length := Nat.ceil_le.mpr bound
  have u : F ⊆ A := sub
  have incl : free G F M ⊆ F := fun _ h => (memFree.mp h).1
  have limit : Dominates G (free G F M) ((failed s J).flatMap (recovery s J)) k := by
    intro t ht N nt nv
    obtain ⟨su,im,d⟩ := joinIM val.1 val.2 nv.1 nv.2
    have mem' : l++t ∈ plans s l := List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
    have h := cap _ (List.mem_flatMap.mpr ⟨l,mem,mem'⟩) _ (appendRep m nt) ⟨su,im⟩
    rw [card_union_of_disjoint d] at h
    unfold k
    omega
  obtain ⟨g,sum⟩ := earned G hn wit hx rv (aliveRep G fr m) (incl.trans u)
    (fun i a j d => sep i (incl a) j (incl d)) len (Nat.le_ceil _) limit
  refine ⟨b,List.mem_range.mpr (Nat.lt_succ_iff.mpr len),g,?_⟩
  have ub : (b:ℝ) < rateK G*k + 1 := Nat.ceil_lt_add_one (mul_nonneg r (Nat.cast_nonneg _))
  have a := congrArg (fun t => rateK G*t) eq
  unfold rateK at ub a ⊢
  linarith only [sum,ub,a,Nat.cast_nonneg (α:=ℝ) M.card]

end
end Extract

/- GearoidDC / Codex. Private H3 extraction. -/
namespace Extract
open H3Test H3Bits IMCounter

open OMA.S_arxiv_1812_05930 Finset
open IM
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B F H U : Finset (Fin n)}
  {M N : Finset (Sym2 (Fin n))} {l t : Chosen} {i j : Fin n} {v u : VList}
noncomputable section

open scoped Classical
def remV (G : SimpleGraph (Fin n)) (M : Finset (Sym2 (Fin n))) := free G univ M
def wt (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) := ∑ e ∈ inside G A, vector G e
def adjLoad (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (i j : Fin n) :=
  IM.star (inside G A) (vector G) i + IM.star (inside G A) (vector G) j

lemma moreFree (sub : M ⊆ N) : remV G N ⊆ remV G M := by
  intro i hi
  obtain ⟨a,b⟩ := memFree.mp hi
  exact memFree.mpr ⟨a,fun e he => b e (sub he)⟩

lemma remInsert (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n) :
    remV G (insert s(i,j) M) = remV G M \ (G.neighborFinset i ∪ G.neighborFinset j) := by
  ext k
  simp only [remV,memFree,mem_univ,true_and,forall_mem_insert,mem_sdiff,mem_union,
    SimpleGraph.mem_neighborFinset,Sym2.mem_iff]
  constructor
  · rintro ⟨h,t⟩
    exact ⟨t,fun o => o.elim (fun a => h _ (.inl rfl) a.symm) (fun a => h _ (.inr rfl) a.symm)⟩
  · rintro ⟨h,t⟩
    refine ⟨?_,h⟩
    rintro a (rfl|rfl) g
    · exact t (.inl g.symm)
    · exact t (.inr g.symm)

lemma demand (G : SimpleGraph (Fin n)) (r : H3Test.Rep l M)
    (insideM : s(i,j) ∈ inside G (remV G M)) :
    takeEdge (graphBits G) l (code i j) = true ↔ 11/8 < adjLoad G (remV G M) i j := by
  have nc : l.any (clash (graphBits G) (code i j)) = false := by
    rw [Bool.eq_false_iff,ne_eq,blocked r]
    rintro ⟨e,he,h⟩
    exact (inFree.mp insideM).2 _ he h
  have p : (0:ℝ) < denom (graphBits G) := by exact_mod_cast denomPos _
  obtain ⟨_,hi,hj⟩ := pairIn.mp insideM
  have rv := aliveRep G (allV G) r
  simp only [takeEdge,nc,Bool.not_false,Bool.true_and,decide_eq_true_eq]
  rw [← Nat.lt_iff_add_one_le,← Nat.cast_lt (α:=ℝ)]
  push_cast
  change _ < 8 * ((rawStar (graphBits G,alive (graphBits G) (vertices (graphBits G)) l) i.val:ℝ)
    + (rawStar (graphBits G,alive (graphBits G) (vertices (graphBits G)) l) j.val:ℝ)) ↔ _
  rw [exactMul G rv hi,exactMul G rv hj]
  unfold adjLoad remV
  constructor
  · intro h
    apply (mul_lt_mul_iff_left₀ p).mp
    linarith
  · intro h
    linarith only [mul_lt_mul_of_pos_right h p]

def toll (G : SimpleGraph (Fin n)) := 5/8 * (degreeBound G:ℝ) + 2
lemma peelFold (hx : feasible G (vector G)) (t : Chosen)
    (legal : ∀ p ∈ t, p ∈ menu (graphBits G))
    (r : H3Test.Rep l M) (ok : Valid G univ M) :
    ∃ P, H3Test.Rep (t.foldl (peelStep (graphBits G)) l) P ∧ Valid G univ P ∧
      M ⊆ P ∧ wt G (remV G M) + toll G*M.card ≤ wt G (remV G P) + toll G*P.card ∧
      ∀ a b, code a b ∈ t → s(a,b) ∈ inside G (remV G P) →
        adjLoad G (remV G P) a b ≤ 11/8 := by
  induction t generalizing M l with
  | nil => exact ⟨M,r,ok,Subset.rfl,le_rfl,by simp⟩
  | cons p t ih =>
    obtain ⟨i,j,rfl,adj⟩ := menu_iff.mp (legal p List.mem_cons_self)
    have tail := fun a ha => legal a (List.mem_cons_of_mem _ ha)
    rw [List.foldl_cons,peelStep]
    split
    next yes =>
      have freeM : s(i,j) ∈ inside G (remV G M) := by
        apply inFree.mpr
        refine ⟨pairIn.mpr ⟨adj,mem_univ _,mem_univ _⟩,?_⟩
        intro e he g
        have h := (blocked r i j (G:=G)).mpr ⟨e,he,g⟩
        simp [takeEdge,h] at yes
      obtain ⟨ok',ne⟩ := added ok _ freeM
      obtain ⟨P,pr,po,s,b,c⟩ := ih tail (repCons r i j) ok'
      refine ⟨P,pr,po,(subset_insert _ _).trans s,?_,?_⟩
      · have pay := cutPay hx _ i j ((demand G r freeM).mp yes)
        apply le_trans _ b
        rw [remInsert,card_insert_of_notMem ne,Nat.cast_add,Nat.cast_one]
        unfold wt toll
        linarith only [pay]
      · intro a d mem f
        rcases List.mem_cons.mp mem with e|h
        · have u : a = i := Fin.ext (congrArg Prod.fst e)
          have v : d = j := Fin.ext (congrArg Prod.snd e)
          subst a d
          exact ((inFree.mp f).2 _ (s (mem_insert_self ..)) (crossSelf (memIn.mp freeM).1)).elim
        · exact c a d h f
    next no =>
      obtain ⟨P,pr,po,s,b,c⟩ := ih tail r ok
      refine ⟨P,pr,po,s,b,?_⟩
      intro a d mem f
      rcases List.mem_cons.mp mem with e|h
      · have u : a = i := Fin.ext (congrArg Prod.fst e)
        have v : d = j := Fin.ext (congrArg Prod.snd e)
        subst a d
        have sub := monoIn (G:=G) (moreFree (G:=G) s)
        have le := le_of_not_gt (mt (demand G r (sub f)).mpr no)
        have mono (k : Fin n) : IM.star (inside G (remV G P)) (vector G) k ≤
            IM.star (inside G (remV G M)) (vector G) k :=
          sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sub)
            (fun _ he _ => hx.1 _ (memIn.mp (mem_filter.mp he).1).1)
        exact (add_le_add (mono i) (mono j)).trans le
      · exact c a d h f

theorem peelSpec (hx : feasible G (vector G)) :
    ∃ M, H3Test.Rep (peeled (graphBits G)) M ∧ Valid G univ M ∧
      VRep (freeze (graphBits G)).2 (remV G M) ∧ capped G (remV G M) (vector G) ∧
      (∑ e ∈ edges G, vector G e) ≤ wt G (remV G M) + toll G*M.card := by
  obtain ⟨P,r,ok,_,b,c⟩ := peelFold hx (menu (graphBits G)) (fun _ h => h)
    (M:=∅) (l:=[]) (by simp [H3Test.Rep]) ⟨empty_subset _,by simp [inducedMatching]⟩
  refine ⟨P,r,ok,aliveRep G (allV G) r,?_,?_⟩
  · intro a ha d hd adj
    exact c a d (menu_iff.mpr ⟨a,d,rfl,adj⟩) (pairIn.mpr ⟨adj,ha,hd⟩)
  · have eq : inside G (remV G ∅) = edges G := by ext; simp [memIn,remV,memFree]
    unfold wt at b ⊢
    simpa only [eq,card_empty,Nat.cast_zero,mul_zero,add_zero] using b
end
end Extract

/- GearoidDC / Codex. Private H3 extraction. -/
namespace Extract
open H3Test H3Bits IMCounter

open OMA.S_arxiv_1812_05930 Finset
open IM
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B F H U : Finset (Fin n)}
  {M N : Finset (Sym2 (Fin n))} {l t : Chosen} {i j : Fin n} {v u : VList}
noncomputable section

open scoped Classical
lemma middle (hn : 2 ≤ n) (wit : LocalWitness G (vector G)) (hx : feasible G (vector G)) (rv : VRep v A)
    (fr : VRep (residual (graphBits G,v)) F)
    (sub : F ⊆ A) (loads : capped G A (vector G))
    (sep : separated G F (IM.star (inside G A) (vector G))) {K : ℕ}
    (cap : Dominates G F ((prefixes (graphBits G,v)).flatMap (plans (graphBits G,v))) K) :
    2 * wt G F ≤ rateK G*K+2 := by
  by_contra! small
  have renew : RenewAll G v F (IM.star (inside G A) (vector G)) (rateK G*K+2) := by
    intro l mem P rep val
    obtain ⟨b,_,h⟩ := prefixPrice hn wit hx rv fr sub sep small cap mem rep val
    exact ⟨_,h⟩
  let s := (graphBits G,v)
  obtain ⟨b,mb,h⟩ := prefixPrice hn wit hx rv fr sub sep small cap
    (l:=[]) (M:=∅) (by simp [prefixes]) (by simp [H3Test.Rep])
    ⟨empty_subset _,by simp [inducedMatching]⟩
  have eq : free G F ∅ = F := by ext; simp [memFree]
  have emp : alive (graphBits G) (residual s) [] = residual s := by simp [alive]
  rw [eq,emp] at h
  simp only [card_empty,Nat.cast_zero,mul_zero,add_zero] at h
  exact insufficient hx sub loads sep h.1 h.2 (cutSpec rv fr sub sep renew mb h.1)
    (extremeSpec rv fr sub renew) small

lemma accounts (G : SimpleGraph (Fin n)) {X Y Z : ℝ} {a b k : ℕ}
    (one : 1 ≤ k) (sz : a+b ≤ k)
    (loss : X ≤ Y + toll G*a) (drop : Y ≤ Z + 1334*b)
    (last : 2*Z ≤ rateK G*(k-a : ℕ)+2) :
    X+1 ≤ (5/8 * (degreeBound G:ℝ) + 300000) * k := by
  rw [Nat.cast_sub (by omega : a ≤ k)] at last
  have ab : (a:ℝ)+b ≤ k := by exact_mod_cast sz
  have kk : (1:ℝ) ≤ k := by exact_mod_cast one
  unfold toll at loss
  unfold rateK at last
  linarith only [loss,drop,last,ab,kk,Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) b]

theorem poolProof : PoolBound := by
  classical
  intro n G wit ne k one best
  obtain ⟨e,he⟩ := ne
  have hn : 2 ≤ n := by
    induction e using Sym2.inductionOn with
    | _ i j =>
      have adj : G.Adj i j := by simpa [edges] using he
      have neq := adj.ne
      omega
  have hx := (initial (singleIM he) (singleton_nonempty e)).1
  obtain ⟨M,r,ok,rv,cap,loss⟩ := peelSpec hx
  let v := (freeze (graphBits G)).2
  let s := (graphBits G,v)
  let A := remV G M
  have bound (l : Chosen) (mem : l ∈ highPairs s :: (prefixes s).flatMap (plans s))
      (N) (rep : H3Test.Rep l N) (val : Valid G A N) : M.card+N.card ≤ k := by
    obtain ⟨_,im,d⟩ := joinIM ok.1 ok.2 val.1 val.2
    have h := best _ (List.mem_map.mpr ⟨l,mem,rfl⟩) _ (appendRep r rep) im
    rwa [card_union_of_disjoint d] at h
  obtain ⟨P,F,rp,vp,fr,sub,sep,drop⟩ := highSpec hx rv
  have size := bound _ List.mem_cons_self _ rp vp
  have limit : Dominates G F ((prefixes s).flatMap (plans s)) (k-M.card) := by
    intro l mem N rep val
    have g := bound l (List.mem_cons_of_mem _ mem) N rep ⟨val.1.trans (monoIn sub),val.2⟩
    omega
  exact accounts G one size loss drop (middle hn wit hx rv fr sub cap sep limit)

end
end Extract

open OMA.S_arxiv_1812_05930 Finset

theorem OMA.solution : OMA.R_arxiv_1812_05930_R1_H3_R1.H1 := by
  classical
  refine ⟨Extract.algorithm,Extract.machine,?_⟩
  intro n G
  obtain ⟨M,im,bits,_,cover⟩ := Extract.validOutput n G
  refine ⟨M,im.1,bits,?_⟩
  intro N hn ne
  obtain ⟨hx,lower⟩ := Extract.initial hn ne
  refine ⟨Extract.vector G,hx,lower,?_⟩
  intro localBound
  have wit : IM.LocalWitness G (Extract.vector G) := by
    intro _ A J ja sep one nz R T r good fit
    exact localBound A J ja sep one nz T (fun t => (r t).i) (fun t => (r t).j)
      (fun t => (r t).u) (fun t => (r t).v) (fun t => (r t).z) (fun t => (r t).f) good fit
  obtain ⟨e,he⟩ := ne
  obtain ⟨f,hf,_⟩ := im.2 e (hn.1 he)
  exact Extract.poolProof n G wit ⟨e,hn.1 he⟩ M.card (card_pos.mpr ⟨f,hf⟩) cover
