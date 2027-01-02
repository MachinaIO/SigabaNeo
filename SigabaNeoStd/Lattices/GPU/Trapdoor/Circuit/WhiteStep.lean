import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.WhiteVotes

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.WhiteNoise
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Compiled Compiled.White Compiled.Ballot Routing
variable {C : Context} {r : C.Input} {p : Plan} {a : Round p}

abbrev Marks (C : Context) := Word C (65*32)
abbrev Batch (C : Context) := Word C (8+64*128)
abbrev Step (C : Context) := Word C (33+(8+64*128))

def active (v : Marks C) (i : ℕ) := (Word.upper 1 64 (block 65 v i)).asFlag
def item (v : Marks C) (i : ℕ) := Word.lower 1 64 (block 65 v i)
def routed (a : Round p) (j : ℕ) := (a.offer (pick a.accept (j-a.made))).value
def batchCode (a : Round p) :=
  BitVec.ofNat 8 a.count ++ Unsigned.pack 128 (fun j ↦ BitVec.ofNat 64 (routed a j))

def compact (v : Marks C) (made : Word C 8) : Batch C :=
  let marks := Word.collectBlocks (label (active v)) 32
  v.shareThree marks made fun x y m ↦
    let count := (ofWord m).add (prefixCount (active x) 32)
    (count.low 8).cat (Word.collectBlocks (route (block 7 y) (item x) (ofWord m)) 128)

theorem compact_eq {v : Marks C} {made : Word C 8}
    (hv : v.bits r = Unsigned.pack 32 (ballotCode a)) (hm : (made.bits r).toNat = a.made) :
    (compact v made).bits r = batchCode a := by
  have votes : ∀ {D : Context} {s : D.Input} {x : Marks D},
      x.bits s = Unsigned.pack 32 (ballotCode a) →
      ∀ j < 32, (active x j).test s = a.accept j := by
    intro D s x hx j hj
    exact Word.asFlag_eq (Word.split_bits (m:=1) (n:=64) (block_eq hx j hj)).1
  have marks := collect_eq (n:=32) (label (active v)) r (tags a.accept)
    (fun _ hi ↦ label_eq (votes hv) hi)
  unfold compact
  apply Word.shareThree_eq
  intro D s x y m hx hy hm'
  rw [hv] at hx
  rw [marks] at hy
  have values : ∀ j < 32, ((item x j).bits s).toNat = (a.offer j).value := by
    intro j hj
    rw [item,(Word.split_bits (m:=1) (n:=64) (block_eq hx j hj)).2,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (a.value_lt j)]
  rw [Word.bits_cat,bits_low,read_add,read_ofWord,hm',hm,prefixCount_eq (votes hx) le_rfl]
  unfold batchCode
  apply congrArg (fun z ↦ BitVec.ofNat 8 a.count ++ z)
  apply collect_eq
  intro j _
  apply BitVec.eq_of_toNat_eq
  rw [route_eq (fun k hk ↦ block_eq hy k hk) values,read_ofWord,hm',hm,BitVec.toNat_ofNat,
    routed,Nat.mod_eq_of_lt (a.value_lt _)]

def stepCode (a : Round p) :=
  BitVec.ofNat 33 a.spent ++
    if p.s.sampling.whiteTies < a.spent then 0 else batchCode a

def finish (p : Plan) (w : Buffer p C) (cards : ℕ → Card C)
    (used : Word C 33) (made : Word C 8) : Step C :=
  let paid := cursor cards (ofWord used) 32
  let votes := Word.collectBlocks (ballot p w cards (ofWord used)) 32
  (paid.low 33).cat (Word.choose ((lit p.s.sampling.whiteTies).lt paid)
    (.constant _ 0) (votes.share made compact))

theorem finish_eq {w : Buffer p C} {cards : ℕ → Card C} {used : Word C 33} {made : Word C 8}
    (h : p.s.Valid) (hw : w.bits r = contents p a.row a.tape) (hc : Supplied r cards a)
    (hu : (used.bits r).toNat = a.used) (hm : (made.bits r).toNat = a.made) :
    (finish p w cards used made).bits r = stepCode a := by
  have he : (cursor cards (ofWord used) 32).read r = a.spent := cursor_eq hc hu le_rfl
  simp only [finish,Word.bits_cat,bits_low,Word.bits_choose,test_lt,read_lit,he,
    decide_eq_true_eq,stepCode]
  by_cases ov : p.s.sampling.whiteTies < a.spent
  · rw [ite_eq_left ov,ite_eq_left ov,Word.bits_constant]; rfl
  rw [ite_eq_right ov,ite_eq_right ov]
  apply congrArg (fun z ↦ BitVec.ofNat 33 a.spent ++ z)
  have hv := collect_eq (n:=32) (ballot p w cards (ofWord used)) r (ballotCode a)
    (fun _ hi ↦ ballot_eq h hw hc hu (not_lt.mp ov) hi)
  apply Word.share_eq
  intro D s x m hx hm'
  exact compact_eq (a:=a) (hx.trans hv) (by rw [hm',hm])

def step (p : Plan) (idx : ℕ) (w : Buffer p C) (used : Word C 33) (made : Word C 8) : Step C :=
  let cards := Word.collectBlocks (draw p idx w) 32
  w.shareThree cards (used.cat made) fun z x u ↦
    finish p z (block 97 x) (Word.upper 33 8 u) (Word.lower 33 8 u)

theorem step_eq {w : Buffer p C} {used : Word C 33} {made : Word C 8} (h : p.s.Valid)
    (ha : a.Valid) (hw : w.bits r = contents p a.row a.tape)
    (hu : (used.bits r).toNat = a.used) (hm : (made.bits r).toNat = a.made) :
    (step p a.index w used made).bits r = stepCode a := by
  have cards := collect_eq (n:=32) (draw p a.index w) r (cardCode a)
    (fun _ hi ↦ draw_eq h ha hw hi)
  unfold step
  apply Word.shareThree_eq
  intro D s z x u hz hx h'
  rw [Word.bits_cat] at h'
  obtain ⟨l,m⟩ := Word.split_bits h'
  exact finish_eq (a:=a) h (hz.trans hw)
    (fun _ hi ↦ block_eq (hx.trans cards) _ hi) (by rw [l,hu]) (by rw [m,hm])

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.WhiteNoise
