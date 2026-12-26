import Lean
/- OEIS A403651, exact counting formula. Lean 4.8.0, no Mathlib. -/
namespace A403651
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def evenRule (x y : Bool) := !(x || y)
def oddRule (x y z : Bool) := (x || y) && !(y && z)
structure St where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool

def l : St → St
  | ⟨a,b,c,d,e,_⟩ => ⟨oddRule a b c, evenRule b c, oddRule b c d,
                        evenRule c d, oddRule c d e, evenRule d e⟩
def r : St → St
  | ⟨_,b,c,d,e,f⟩ => ⟨evenRule b c, oddRule b c d, evenRule c d,
                        oddRule c d e, evenRule d e, oddRule d e f⟩
def score (x : Bool) : Int := if x then -1 else 1
def w : Nat → St → Int
  | 0,s => score s.f
  | m+1,s => w m (l s) + w m (r s)

theorem cert (s : St) : w 7 s = w 6 s + w 5 s := by
  rcases s with ⟨a,b,c,d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem stable (m : Nat) (s : St) :
    w (m+7) s = w (m+6) s + w (m+5) s := by
  induction m generalizing s with
  | zero => exact cert s
  | succ m ih =>
    change w (m+7) (l s) + w (m+7) (r s) =
      (w (m+6) (l s) + w (m+6) (r s)) + (w (m+5) (l s) + w (m+5) (r s))
    rw [ih, ih (r s)]
    omega

-- A block beginning at 6*2^m consists of descendants of states 6 through 11.
def total (m : Nat) : Int :=
  w m ⟨true,true,true,false,false,false⟩ +
  w m ⟨true,true,false,false,false,false⟩ +
  w m ⟨true,false,false,false,false,false⟩ +
  w m ⟨false,false,false,false,false,true⟩ +
  w m ⟨false,false,false,false,true,false⟩ +
  w m ⟨false,false,false,true,false,true⟩

theorem recurrence (m : Nat) : total (m+2) = total (m+1) + total m := by
  match m with
  | 0 | 1 | 2 | 3 | 4 => decide
  | t+5 =>
    change total (t+7) = total (t+6) + total (t+5)
    unfold total
    simp only [stable t]
    omega

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib (n+1) + fib n

theorem delta : ∀ m, total m + 2 * (fib m : Int) = 2 * (fib (m+1) : Int)
  | 0 => by decide
  | 1 => by decide
  | m+2 => by
    have h := delta m
    have g := delta (m+1)
    rw [recurrence]
    have e : fib (m+2) = fib (m+1) + fib m := by rw [fib]
    have f : fib (m+2+1) = fib (m+2) + fib (m+1) := by rw [fib]
    change total (m+1) + total m + 2 * (fib (m+2) : Int) = 2 * (fib (m+2+1) : Int)
    change total (m+1) + 2 * (fib (m+1) : Int) = 2 * (fib (m+2) : Int) at g
    omega

structure Rules (b : Nat → Bool) : Prop where
  start : b 0 = false ∧ b 1 = true ∧ b 2 = true ∧ b 3 = true
  ev : ∀ i, b (2*i+4) = evenRule (b i) (b (i+1))
  od : ∀ i, b (2*i+5) = oddRule (b i) (b (i+1)) (b (i+2))

def state (b : Nat → Bool) (i : Nat) : St :=
  ⟨b (i-5),b (i-4),b (i-3),b (i-2),b (i-1),b i⟩

variable {b : Nat → Bool}
theorem split (h : Rules b) (i : Nat) (hi : 6 ≤ i) :
    state b (2*i) = l (state b i) ∧ state b (2*i+1) = r (state b i) := by
  obtain ⟨j,rfl⟩ : ∃ j, i = j+6 := ⟨i-6,by omega⟩
  unfold state l r

  simp only [Nat.mul_add]
  have u := h.od (j+1)
  have v := h.ev (j+2)
  have x := h.od (j+2)
  have y := h.ev (j+3)
  have z := h.od (j+3)
  have t := h.ev (j+4)
  have g := h.od (j+4)
  simp only [Nat.mul_add] at u v x y z t g
  constructor
  all_goals congr 1 <;> assumption

def pref (b : Nat → Bool) : Nat → Int
  | 0 => 0
  | n+1 => pref b n + score (b n)

theorem block (h : Rules b) (m i : Nat) (hi : 6 ≤ i) :
    pref b ((i+1)*2^m) - pref b (i*2^m) = w m (state b i) := by
  induction m generalizing i with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one]
    change pref b (i+1) - pref b i = score (b i)
    rw [pref]
    omega
  | succ m ih =>
    have a := ih (2*i) (by omega)
    have c := ih (2*i+1) (by omega)
    rw [(split h i hi).1] at a
    rw [(split h i hi).2] at c
    rw [Nat.pow_succ, Nat.mul_comm (2^m), ← Nat.mul_assoc, ← Nat.mul_assoc,
      Nat.mul_comm (i+1) 2, Nat.mul_comm i 2, Nat.mul_add, w]
    change pref b ((2*i+1+1)*2^m) - pref b (2*i*2^m) = _
    omega

theorem initial (h : Rules b) :
    pref b 6 = 0 ∧ ∀ m, total m =
      w m (state b 6) + w m (state b 7) + w m (state b 8) +
      w m (state b 9) + w m (state b 10) + w m (state b 11) := by
  obtain ⟨h0,h1,h2,h3⟩ := h.start
  have h4 : b 4 = evenRule (b 0) (b 1) := h.ev 0
  have h5 : b 5 = oddRule (b 0) (b 1) (b 2) := h.od 0
  have h6 : b 6 = evenRule (b 1) (b 2) := h.ev 1
  have h7 : b 7 = oddRule (b 1) (b 2) (b 3) := h.od 1
  have h8 : b 8 = evenRule (b 2) (b 3) := h.ev 2
  have h9 : b 9 = oddRule (b 2) (b 3) (b 4) := h.od 2
  have h10 : b 10 = evenRule (b 3) (b 4) := h.ev 3
  have h11 : b 11 = oddRule (b 3) (b 4) (b 5) := h.od 3
  constructor
  · simp [pref,h5,h4,h3,h2,h1,h0,score,evenRule,oddRule]
  · intro m
    simp [state,h11,h10,h9,h8,h7,h6,h5,h4,h3,h2,h1,h0,evenRule,oddRule]
    <;> rfl

theorem prefixFib (h : Rules b) (m : Nat) :
    pref b (6*2^m) = 2 * (fib m : Int) := by
  induction m with
  | zero => simpa [fib] using (initial h).1
  | succ m ih =>
    have d := delta m
    rw [(initial h).2 m] at d
    have a6 := block h m 6 (by decide)
    have a7 := block h m 7 (by decide)
    have a8 := block h m 8 (by decide)
    have a9 := block h m 9 (by decide)
    have a10 := block h m 10 (by decide)
    have a11 := block h m 11 (by decide)
    rw [Nat.pow_succ, Nat.mul_comm (2^m), ← Nat.mul_assoc]
    simp only [Nat.reduceAdd, Nat.reduceMul] at *
    omega


-- Consecutive retained integers and the original exclusion rule.
def Next (s : Nat → Bool) (x y : Nat) : Prop :=
  s x = true ∧ s y = true ∧ x < y ∧ ∀ j, x < j → j < y → s j = false

def Blocked (s : Nat → Bool) (t : Nat) : Prop :=
  ∃ x y z, Next s x y ∧ Next s y z ∧ z + (y-x) = t

-- Scanning the positive integers greedily: odd candidates cannot be
-- excluded. A triple x,y,z excludes exactly 2*(z+(y-x)), strictly above z.
structure Greedy (s : Nat → Bool) : Prop where
  zero : s 0 = false
  odd : ∀ i, s (2*i+1) = true
  even : ∀ t, 0 < t → (s (2*t) = true ↔ ¬ Blocked s t)

variable {s : Nat → Bool}
theorem near (h : Greedy s) {x y : Nat} (p : Next s x y) :
    y = x+1 ∨ (y = x+2 ∧ s (x+1) = false) := by
  have a := p.2.2.1
  by_cases e : y = x+1
  · exact .inl e
  have u := p.2.2.2 (x+1) (by omega) (by omega)
  have v : y ≤ x+2 := by
    apply Classical.byContradiction
    intro ht
    have c := p.2.2.2 (2*((x+1)/2)+1) (by omega) (by omega)
    rw [h.odd] at c
    contradiction
  exact .inr ⟨by omega,u⟩

def mask (a b c d e f : Bool) : Bool :=
  (a && b && c) || (a && !b && c && d) ||
  (b && c && !d && e) || (b && !c && d && !e && f)

theorem masks (h : Greedy s) (t : Nat) (ht : 6 ≤ t) :
    Blocked s t ↔ mask (s (t-1)) (s (t-2)) (s (t-3))
      (s (t-4)) (s (t-5)) (s (t-6)) = true := by
  have bn (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide
  simp only [mask,Bool.or_eq_true,Bool.and_eq_true,bn]
  constructor
  · rintro ⟨x,y,z,p,q,e⟩
    have a := p.1
    have b := q.1
    have c := q.2.1
    rcases near h p with u|⟨u,f⟩ <;> rcases near h q with v|⟨v,g⟩
    · left; left; left
      rw [show t-1=z by omega,show t-2=y by omega,show t-3=x by omega]
      exact ⟨⟨c,b⟩,a⟩
    · left; left; right
      rw [show t-1=z by omega,show t-2=y+1 by omega,show t-3=y by omega,show t-4=x by omega]
      exact ⟨⟨⟨c,g⟩,b⟩,a⟩
    · left; right
      rw [show t-2=z by omega,show t-3=y by omega,show t-4=x+1 by omega,show t-5=x by omega]
      exact ⟨⟨⟨c,b⟩,f⟩,a⟩
    · right
      rw [show t-2=z by omega,show t-3=y+1 by omega,show t-4=y by omega,
          show t-5=x+1 by omega,show t-6=x by omega]
      exact ⟨⟨⟨⟨c,g⟩,b⟩,f⟩,a⟩
  · rintro (((⟨⟨c,b⟩,a⟩|⟨⟨⟨c,g⟩,b⟩,a⟩)|⟨⟨⟨c,b⟩,f⟩,a⟩)|⟨⟨⟨⟨c,g⟩,b⟩,f⟩,a⟩)
    · exact ⟨t-3,t-2,t-1,⟨a,b,by omega,by intros; omega⟩,
        ⟨b,c,by omega,by intros; omega⟩,by omega⟩
    · exact ⟨t-4,t-3,t-1,⟨a,b,by omega,by intros; omega⟩,
        ⟨b,c,by omega,by intro j u v; rw [show j=t-2 by omega]; exact g⟩,by omega⟩
    · exact ⟨t-5,t-3,t-2,⟨a,b,by omega,by intro j u v; rw [show j=t-4 by omega]; exact f⟩,
        ⟨b,c,by omega,by intros; omega⟩,by omega⟩
    · exact ⟨t-6,t-4,t-2,⟨a,b,by omega,by intro j u v; rw [show j=t-5 by omega]; exact f⟩,
        ⟨b,c,by omega,by intro j u v; rw [show j=t-3 by omega]; exact g⟩,by omega⟩


def bits (s : Nat → Bool) (i : Nat) := s (2*i)

theorem rules (h : Greedy s) : Rules (bits s) := by
  have small : ∀ t, 0 < t → t < 4 → s (2*t) = true := by
    intro t ht hu
    apply (h.even t ht).mpr
    rintro ⟨x,y,z,p,q,e⟩
    have xp : x ≠ 0 := by
      intro ex
      have he := p.1
      rw [ex,h.zero] at he
      contradiction
    have a := p.2.2.1
    have c := q.2.2.1
    omega
  have a : s 1 = true := h.odd 0
  have b : s 2 = true := small 1 (by decide) (by decide)
  have c : s 3 = true := h.odd 1
  have d : s 4 = true := small 2 (by decide) (by decide)
  have ne4 : Blocked s 4 := ⟨1,2,3,⟨a,b,by decide,by intros; omega⟩,
    ⟨b,c,by decide,by intros; omega⟩,rfl⟩
  have ne5 : Blocked s 5 := ⟨2,3,4,⟨b,c,by decide,by intros; omega⟩,
    ⟨c,d,by decide,by intros; omega⟩,rfl⟩
  constructor
  · exact ⟨h.zero,b,d,small 3 (by decide) (by decide)⟩
  · intro i
    unfold bits
    apply Bool.eq_iff_iff.mpr
    rw [h.even _ (by omega)]
    cases i with
    | zero => simp [ne4,evenRule,b,h.zero]
    | succ j =>
      change (¬ Blocked s (2*j+6)) ↔ evenRule (s (2*j+2)) (s (2*j+4)) = true
      rw [masks h _ (by omega)]
      change (¬ mask (s (2*(j+2)+1)) (s (2*j+4)) (s (2*(j+1)+1))
        (s (2*j+2)) (s (2*j+1)) (s (2*j)) = true) ↔ _
      rw [h.odd,h.odd,h.odd]
      cases s (2*j+4) <;> cases s (2*j+2) <;> cases s (2*j) <;> decide
  · intro i
    unfold bits
    apply Bool.eq_iff_iff.mpr
    rw [h.even _ (by omega)]
    cases i with
    | zero => simp [ne5,oddRule,b,d,h.zero]
    | succ j =>
      change (¬ Blocked s (2*j+7)) ↔ oddRule (s (2*j+2)) (s (2*j+4)) (s (2*j+6)) = true
      rw [masks h _ (by omega)]
      change (¬ mask (s (2*j+6)) (s (2*(j+2)+1)) (s (2*j+4))
        (s (2*(j+1)+1)) (s (2*j+2)) (s (2*j+1)) = true) ↔ _
      rw [h.odd,h.odd,h.odd]
      cases s (2*j+6) <;> cases s (2*j+4) <;> cases s (2*j+2) <;> decide

-- count s N counts retained integers in [0,N); 0 is never retained.
def count (s : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => count s n + (s n).toNat

theorem count_pref (h : Greedy s) (n : Nat) :
    2 * (count s (2*n) : Int) + pref (bits s) n = 3 * (n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, count, count, h.odd, pref]
    unfold bits score
    unfold bits at ih
    cases s (2*n) <;> simp [Bool.toNat] <;> omega

theorem exact_count (h : Greedy s) (m : Nat) :
    count s (12*2^m) + fib m = 9*2^m := by
  have p := count_pref h (6*2^m)
  rw [prefixFib (rules h), ← Nat.mul_assoc] at p
  simp only [Nat.reduceMul, Int.ofNat_mul] at p
  omega





-- Existence: each decision only uses earlier decisions.
theorem transfer {u v : Nat → Bool} {n t : Nat} (ht : t ≤ n)
    (e : ∀ j, j < n → u j = v j) (p : Blocked u t) : Blocked v t := by
  obtain ⟨x,y,z,a,c,g⟩ := p
  have h1 := a.2.2.1
  have h2 := c.2.2.1
  have step : ∀ i j, j < n → Next u i j → Next v i j := by
    intro i j hj q
    obtain ⟨qi,qj,qij,d⟩ := q
    refine ⟨(e i (by omega)).symm.trans qi,(e j hj).symm.trans qj,qij,?_⟩
    intro k hk hk'
    rw [← e k (by omega)]
    exact d k hk hk'
  exact ⟨x,y,z,step x y (by omega) a,step y z (by omega) c,g⟩

open Classical in
noncomputable def nextBit (n : Nat) (recall : ∀ j, j < n → Bool) : Bool :=
  if n = 0 then false else if n % 2 = 1 then true else
  if Blocked (fun j => if h : j < n then recall j h else false) (n/2)
    then false else true

noncomputable def seq : Nat → Bool :=
  WellFounded.fix (C := fun _ : Nat => Bool) Nat.lt_wfRel.wf nextBit

theorem unroll (n : Nat) :
    seq n = nextBit n (fun j _ => seq j) := by
  exact WellFounded.fix_eq Nat.lt_wfRel.wf nextBit n

theorem built : Greedy seq := by
  constructor
  · rw [unroll]; simp [nextBit]
  · intro i
    rw [unroll]
    simp [nextBit,show 2*i+1 ≠ 0 by omega,show (2*i+1)%2 = 1 by omega]
  · intro t ht
    let u := fun j => if j < 2*t then seq j else false
    have eq : ∀ j, j < 2*t → u j = seq j := by
      intro j hj
      simp [u,hj]
    have iffB : Blocked u t ↔ Blocked seq t :=
      ⟨transfer (by omega) eq, transfer (by omega) (fun j hj => (eq j hj).symm)⟩
    rw [unroll]
    simp only [nextBit,show 2*t ≠ 0 by omega,show (2*t)%2 ≠ 1 by omega,
      if_false,show 2*t/2 = t by omega]
    simp [← iffB,u]

theorem formula (m : Nat) : count seq (12*2^m) = 9*2^m - fib m := by
  have h := exact_count built m
  omega

end A403651

namespace A403651
-- Increasing sequences are represented by their ranges in the positive integers.
-- Unboundedness guarantees infinitely many terms.
structure Legal (s : Nat → Bool) : Prop where
  zero : s 0 = false
  one : s 1 = true
  two : s 2 = true
  infinite : ∀ n : Nat, ∃ j, n < j ∧ s j = true
  avoid : ∀ x y z n : Nat, Next s x y → Next s y z → s n = true →
    (n : Int) ≠ -2*(x : Int) + 2*(y : Int) + 2*(z : Int)

-- At the first difference, the sequence retaining the smaller number wins.
def Earliest (s : Nat → Bool) : Prop :=
  Legal s ∧ ∀ u, Legal u → ∀ n, (∀ j, j < n → s j = u j) →
    u n = true → s n = true

theorem original : Earliest seq := by
  have h := built
  constructor
  · refine ⟨h.zero,h.odd 0,(rules h).start.2.1,?_,?_⟩
    · intro n
      exact ⟨2*n+1,by omega,h.odd n⟩
    · intro x y z n a b c e
      have xy := a.2.2.1
      have yz := b.2.2.1
      have en : n = 2*(z+(y-x)) := by omega
      rw [en] at c
      exact ((h.even _ (by omega)).mp c) ⟨x,y,z,a,b,rfl⟩
  · intro u hu n same hn
    have pos : n ≠ 0 := by
      intro he
      rw [he,hu.zero] at hn
      contradiction
    by_cases o : n%2 = 1
    · rw [show n = 2*(n/2)+1 by omega]
      exact h.odd _
    · have en : n = 2*(n/2) := by omega
      rw [en]
      apply (h.even _ (by omega)).mpr
      intro p
      obtain ⟨x,y,z,a,b,e⟩ := transfer (by omega) same p
      have xy := a.2.2.1
      exact hu.avoid x y z n a b hn (by omega)

theorem unique_original {s : Nat → Bool} (hs : Earliest s) : s = seq := by
  funext n
  induction n using Nat.strongInductionOn
  rename_i n ih
  apply Bool.eq_iff_iff.mpr
  exact ⟨original.2 s hs.1 n (fun j hj => (ih j hj).symm), hs.2 seq original.1 n ih⟩

-- Exact count through 12*2^m-1 inclusive. Writing the equation with
-- addition also rules out any ambiguity from truncated Nat subtraction.
theorem oeis_statement (s : Nat → Bool) (hs : Earliest s) (m : Nat) :
    count s (12*2^m-1+1) + fib m = 9*2^m := by
  rw [unique_original hs, Nat.sub_add_cancel (by have := Nat.two_pow_pos m; omega)]
  exact exact_count built m

end A403651

namespace A403651
/- Universal dyadic prefix formula. All counts are half-open, excluding 0. -/
variable {b : Nat → Bool} {s : Nat → Bool}

def recAt (b : Nat → Bool) (c t : Nat) : Prop :=
  pref b (c*2^(t+2)) = pref b (c*2^(t+1)) + pref b (c*2^t)

theorem large (h : Rules b) (c t : Nat) (hc : 6 ≤ c) : recAt b c (t+5) := by
  obtain ⟨k,rfl⟩ : ∃ k, c = 6+k := ⟨c-6,by omega⟩
  induction k with
  | zero =>
    unfold recAt
    simp only [Nat.add_zero, prefixFib h]
    rw [fib]
    omega
  | succ k ih =>
    have u := block h (t+5) (6+k) (by omega)
    have v := block h (t+6) (6+k) (by omega)
    have z := block h (t+7) (6+k) (by omega)
    rw [stable] at z
    unfold recAt at *
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega

-- The only extra prefixes needed below the block threshold have
-- normalized leading multipliers 6, 8 or 10.
def extra (m : Nat) (long : Bool) : Int :=
  2 * (fib m : Int) +
  w m ⟨true,true,true,false,false,false⟩ +
  w m ⟨true,true,false,false,false,false⟩ +
  (if long then w m ⟨true,false,false,false,false,false⟩ +
                w m ⟨false,false,false,false,false,true⟩ else 0)

theorem smallPrefixes (h : Rules b) (m : Nat) :
    pref b (8*2^m) = extra m false ∧ pref b (10*2^m) = extra m true := by
  have z := prefixFib h m
  have p := block h m 6 (by decide)
  have q := block h m 7 (by decide)
  have r' := block h m 8 (by decide)
  have t := block h m 9 (by decide)
  obtain ⟨h0,h1,h2,h3⟩ := h.start
  have h4 : b 4 = evenRule (b 0) (b 1) := h.ev 0
  have h5 : b 5 = oddRule (b 0) (b 1) (b 2) := h.od 0
  have h6 : b 6 = evenRule (b 1) (b 2) := h.ev 1
  have h7 : b 7 = oddRule (b 1) (b 2) (b 3) := h.od 1
  have h8 : b 8 = evenRule (b 2) (b 3) := h.ev 2
  have h9 : b 9 = oddRule (b 2) (b 3) (b 4) := h.od 2
  simp [state,h9,h8,h7,h6,h5,h4,h3,h2,h1,h0,evenRule,oddRule] at p q r' t
  simp only [extra,if_true,Bool.false_eq_true,if_false]
  omega

theorem smallCheck (h : Rules b) :
    (∀ c, 1 ≤ c → c < 6 → recAt b c 5) ∧
    pref b 16 = 2 ∧ pref b 32 = 4 ∧ pref b 64 = 4 := by
  have v16 : pref b 16 = 2 := by
    change pref b (8*2^1) = _
    rw [(smallPrefixes h 1).1]
    decide
  have v32 : pref b 32 = 4 := by
    change pref b (8*2^2) = _
    rw [(smallPrefixes h 2).1]
    decide
  have v64 : pref b 64 = 4 := by
    change pref b (8*2^3) = _
    rw [(smallPrefixes h 3).1]
    decide
  have v96 : pref b 96 = 6 := by
    change pref b (6*2^4) = _
    rw [prefixFib h]
    decide
  have v128 : pref b 128 = 8 := by
    change pref b (8*2^4) = _
    rw [(smallPrefixes h 4).1]
    decide
  have v160 : pref b 160 = 8 := by
    change pref b (10*2^4) = _
    rw [(smallPrefixes h 4).2]
    decide
  have v192 : pref b 192 = 10 := by
    change pref b (6*2^5) = _
    rw [prefixFib h]
    decide
  have v256 : pref b 256 = 12 := by
    change pref b (8*2^5) = _
    rw [(smallPrefixes h 5).1]
    decide
  have v320 : pref b 320 = 12 := by
    change pref b (10*2^5) = _
    rw [(smallPrefixes h 5).2]
    decide
  have v384 : pref b 384 = 16 := by
    change pref b (6*2^6) = _
    rw [prefixFib h]
    decide
  have v512 : pref b 512 = 20 := by
    change pref b (8*2^6) = _
    rw [(smallPrefixes h 6).1]
    decide
  have v640 : pref b 640 = 20 := by
    change pref b (10*2^6) = _
    rw [(smallPrefixes h 6).2]
    decide
  refine ⟨?_,v16,v32,v64⟩
  intro c h1 h2
  have hc : c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl <;>
    simp only [recAt,Nat.reduceAdd,Nat.reducePow,Nat.reduceMul] <;> omega

theorem universalPref (h : Rules b) (c t : Nat) (hc : 0 < c) :
    recAt b c (t+5) := by
  induction t generalizing c with
  | zero =>
    by_cases e : 6 ≤ c
    · exact large h c 0 e
    · exact (smallCheck h).1 c hc (by omega)
  | succ t ih =>
    have u := ih (c*2) (by omega)
    unfold recAt at *
    simp only [Nat.mul_assoc c 2, ← Nat.pow_succ'] at u
    exact u


-- For m >= 2 the subtracted term is exactly 3/4 of the length.
def dev (s : Nat → Bool) (c m : Nat) : Int :=
  (count s (c*2^m) : Int) - 3 * ((c*2^(m-2) : Nat) : Int)

theorem dev_pref (h : Greedy s) (c t : Nat) :
    2 * dev s c (t+2) + pref (bits s) (c*2^(t+1)) = 0 := by
  have a := count_pref h (c*2^(t+1))
  rw [Nat.mul_comm 2, Nat.mul_assoc] at a
  change 2 * (count s (c*2^(t+2)) : Int) + pref (bits s) (c*2^(t+1)) =
      3 * ((c*2^(t+1) : Nat) : Int) at a
  have e : c*2^(t+1) = c*2^t*2 := by rw [Nat.pow_succ,Nat.mul_assoc]
  rw [e] at a
  unfold dev
  rw [e,Nat.add_sub_cancel]
  simp only [Int.ofNat_mul] at *
  omega

theorem dyadicRec (h : Greedy s) (c : Nat) (hc : 0 < c) (m : Nat) (hm : 6 ≤ m) :
    dev s c (m+2) = dev s c (m+1) + dev s c m := by
  obtain ⟨t,rfl⟩ : ∃ t, m = t+6 := ⟨m-6,by omega⟩
  have p := universalPref (rules h) c t hc
  unfold recAt at p
  have a := dev_pref h c (t+4)
  have d := dev_pref h c (t+5)
  have e := dev_pref h c (t+6)
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  omega

def uCoeff (s : Nat → Bool) (c : Nat) : Int := 13*dev s c 7 - 21*dev s c 6
def vCoeff (s : Nat → Bool) (c : Nat) : Int := 13*dev s c 6 - 8*dev s c 7
def lin (u v : Int) (m : Nat) : Int :=
  u * (fib m : Int) + v * (fib (m+1) : Int)

theorem linRec (u v : Int) (m : Nat) :
    lin u v (m+2) = lin u v (m+1) + lin u v m := by
  have e : fib (m+2) = fib (m+1) + fib m := by rw [fib]
  have f : fib (m+2+1) = fib (m+2) + fib (m+1) := by rw [fib]
  unfold lin
  rw [f]
  change u * (fib (m+2) : Int) + v * ((fib (m+2) + fib (m+1) : Nat) : Int) =
    u * (fib (m+1) : Int) + v * (fib (m+2) : Int) +
    (u * (fib m : Int) + v * (fib (m+1) : Int))
  rw [e]
  simp only [Int.ofNat_add, Int.mul_add]
  omega

theorem closed (h : Greedy s) (c : Nat) (hc : 0 < c) (m : Nat) (hm : 6 ≤ m) :
    dev s c m = lin (uCoeff s c) (vCoeff s c) m := by
  induction m using Nat.strongInductionOn
  rename_i n ih
  match n with
  | 6 =>
    unfold lin uCoeff vCoeff
    rw [show fib 6 = 8 by decide, show fib (6+1) = 13 by decide]
    omega
  | 7 =>
    unfold lin uCoeff vCoeff
    rw [show fib 7 = 13 by decide, show fib (7+1) = 21 by decide]
    omega
  | k+8 =>
    rw [dyadicRec h c hc (k+6) (by omega),linRec _ _ (k+6)]
    rw [ih (k+6+1) (by omega) (by omega),ih (k+6) (by omega) (by omega)]
  | 0 | 1 | 2 | 3 | 4 | 5 => omega

theorem universal (hs : Earliest s) (c m : Nat) (hc : 0 < c) (hm : 6 ≤ m) :
    (count s (c*2^m) : Int) =
    3 * ((c*2^(m-2) : Nat) : Int) + uCoeff s c * (fib m : Int) +
      vCoeff s c * (fib (m+1) : Int) := by
  rw [unique_original hs]
  have e := closed built c hc m hm
  unfold dev lin at e
  omega

theorem sharp (hs : Earliest s) :
    ¬ ∃ u v : Int, ∀ m : Nat, 5 ≤ m → dev s 1 m = lin u v m := by
  rw [unique_original hs]
  rintro ⟨u,v,z⟩
  obtain ⟨_,a,b',d⟩ := smallCheck (rules built)
  have p := dev_pref built 1 3
  have q := dev_pref built 1 4
  have r' := dev_pref built 1 5
  have g := linRec u v 5
  rw [← z 7 (by decide), ← z 6 (by decide), ← z 5 (by decide)] at g
  simp only [Nat.reduceAdd,Nat.reducePow,Nat.reduceMul] at p q r' g
  omega

#print axioms original
#print axioms universal
#print axioms sharp
end A403651
namespace A403651
theorem external_check (c m : Nat) (hc : c > 0) (hm : m ≥ 6) :
    let a : Int := (count seq (64*c) : Int) - 48*(c : Int)
    let b : Int := (count seq (128*c) : Int) - 96*(c : Int)
    (count seq (c*2^m) : Int) = 3 * ((c*2^(m-2) : Nat) : Int)
      + (13*b-21*a) * (fib m : Int) + (13*a-8*b) * (fib (m+1) : Int) := by
  have x : dev seq c 6 = (count seq (64*c) : Int) - 48*(c : Int) := by
    unfold dev
    rw [Nat.mul_comm 64 c]
    simp only [Nat.reduceSub,Nat.reducePow,Int.ofNat_mul]
    omega
  have y : dev seq c 7 = (count seq (128*c) : Int) - 96*(c : Int) := by
    unfold dev
    rw [Nat.mul_comm 128 c]
    simp only [Nat.reduceSub,Nat.reducePow,Int.ofNat_mul]
    omega
  rw [universal original c m hc hm]
  unfold uCoeff vCoeff
  rw [x,y]
#print axioms external_check
#print axioms unique_original
#check sharp original
end A403651
