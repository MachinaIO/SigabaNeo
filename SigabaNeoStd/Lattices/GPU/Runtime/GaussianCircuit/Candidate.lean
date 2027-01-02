import SigabaNeoStd.Lattices.GPU.Runtime.GaussianCircuit.Accept

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample.Nand
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

open Sample
local notation "B" => (2^64 : ℕ)
local notation "D" => (B*B)


open NatWire
variable {C : Context} {v : Input} {r : C.Input} {i : ℕ} {t : TapeWord C v.words}
  {k x z : Draw}

def magnitudeGates (v : Input) (t : TapeWord C v.words) (k : Fetch C) :=
  if v.box then bounded v (v.bound+1) t k.cur
  else
    (pull v.words t k.cur (lit v.scale)).share k.pack fun z a ↦
      let b := fetch z
      let y := fetch a
      Fetch.pack ⟨b.value.add (y.value.shl v.scale),b.cur,y.ok.and b.ok⟩

theorem magnitude_eq (h : Valid v) (tape : TapeOk v i t r) (a : Fetch C)
    (e : a.view r = k) (fit : FitsDraw v k) :
    (magnitudeGates v t a).bits r = drawBits (v.magnitude i k) := by
  have cur : a.cur.view r = k.cur := congrArg Draw.cur e
  have ok : (a.cur.view r).Valid v.words := cur.symm ▸ fit.1
  rw [magnitudeGates,Input.magnitude]
  split
  · rw [bounded_eq h tape _ ok (by omega) (by have := h.bound;omega),cur]
  · have p := pull_eq h tape a.cur (lit v.scale) ok (by rw [read_lit];have := h.scale;omega)
    rw [cur,read_lit] at p
    apply Word.share_eq
    intro E s z b hz hb
    rw [Fetch.pack_eq,e] at hb
    have hk := fetch_eq h fit hb
    have hj := fetch_eq h (read_fits v i fit.1 (show v.scale ≤ 64 by have := h.scale;omega))
      (hz.trans p)
    rw [Fetch.pack_eq,Fetch.view,read_add,read_shl,Flag.test_and]
    exact congrArg drawBits (congrArg₂ (fun j d : Draw ↦
      Draw.mk (j.value+d.value*2^v.scale) j.cur (d.ok && j.ok)) hj hk)

def tooFar (v : Input) (x : NatWire C) : Flag C :=
  let y := x.rem v.center
  ((lit v.bound).lt y).and ((Flag.lit (decide (v.center%B = 0))).or
    ((lit v.bound).lt ((lit v.center).sub y)))

theorem tooFar_eq (v : Input) (x : NatWire C) (r : C.Input) :
    (tooFar v x).test r = v.far (x.read r) := by
  simp only [tooFar,Flag.test_and,Flag.test_or,Flag.test_lit,test_lt,
    read_rem,read_lit,read_sub,Input.far]

def outsideGates (x : NatWire C) (sign : Flag C) : Flag C :=
  ((x.eq (lit 0)).and sign).or ((mux sign (lit (2^63)) (lit (2^63-1))).lt x)

theorem outside_eq (x : NatWire C) (sign : Flag C) (r : C.Input) :
    (outsideGates x sign).test r = Input.outside (x.read r) (sign.test r) := by
  simp only [outsideGates,Flag.test_or,Flag.test_and,NatWire.test_eq,test_lt,
    read_mux,read_lit,Input.outside]

def reviewDraw (v : Input) (i : ℕ) (k x z : Draw) :=
  let sign := decide (z.value ≠ 0)
  let ok := x.ok && z.ok
  if Input.outside x.value sign || v.far x.value || !ok then (⟨0,z.cur,ok⟩ : Draw)
  else v.accept i x.value k.value z.cur

private def reviewGates (v : Input) (t : TapeWord C v.words) (k : NatWire C) (x z : Fetch C) :=
  let sign := (z.value.eq (lit 0)).inv
  let ok := x.ok.and z.ok
  let test := ((outsideGates x.value sign).or (tooFar v x.value)).or ok.inv
  Word.choose test (Fetch.pack ⟨lit 0,z.cur,ok⟩) (acceptGates v t z.cur x.value k)

private theorem review_eq (h : Valid v) (tape : TapeOk v i t r)
    (a : NatWire C) (b f : Fetch C) (ha : a.read r = k.value) (hb : b.view r = x)
    (hf : f.view r = z) (limit : k.value ≤ 2^63) (hx : x.value < B) (ok : z.cur.Valid v.words) :
    (reviewGates v t a b f).bits r = drawBits (reviewDraw v i k x z) := by
  have hxb : b.value.read r = x.value := congrArg Draw.value hb
  have hxf : f.value.read r = z.value := congrArg Draw.value hf
  have hcb : b.ok.test r = x.ok := congrArg Draw.ok hb
  have hcf : f.ok.test r = z.ok := congrArg Draw.ok hf
  have hcu : f.cur.view r = z.cur := congrArg Draw.cur hf
  have e := accept_eq h tape f.cur b.value a (by rw [hcu];exact ok)
    (by rw [hxb];exact hx) (by rw [ha];exact limit)
  simp only [reviewGates,Word.bits_choose,Flag.test_or,Flag.test_inv,Flag.test_and,
    outside_eq,tooFar_eq,NatWire.test_eq,read_lit,← decide_not,Fetch.pack_eq,Fetch.view,
    e,hxb,hxf,hcb,hcf,hcu,ha,reviewDraw,ne_eq]
  split <;> rfl

abbrev pairWidth := drawWidth+64
def pairBits (d : Draw) (a : ℕ) := drawBits d ++ BitVec.ofNat 64 a

def signedGates (x : NatWire C) (sign : Flag C) := mux sign (((lit B).sub x).clip 64) x

theorem signed_eq (x : NatWire C) (sign : Flag C) (r : C.Input) :
    (signedGates x sign).read r = Input.signed (x.read r) (sign.test r) := by
  simp only [signedGates,read_mux,read_clip,read_sub,read_lit,Input.signed]

/-- Keep the sampled magnitude and sign for the output. Acceptance consumes
further bits but never runs the proposal circuit a second time. -/
def withSign (v : Input) (t : TapeWord C v.words) (k : NatWire C) (x : Fetch C) :=
  (pull v.words t x.cur (lit 1)).shareThree t ((k.low 64).cat x.pack) fun z y data ↦
    let a := ofWord (Word.upper 64 drawWidth data)
    let b := fetch (Word.lower 64 drawWidth data)
    let d := fetch z
    (reviewGates v y a b d).cat ((signedGates b.value (d.value.eq (lit 0)).inv).low 64)

theorem withSign_eq (h : Valid v) (tape : TapeOk v i t r) (a : NatWire C) (b : Fetch C)
    (ha : a.read r = k.value) (hb : b.view r = x)
    (limit : k.value ≤ 2^63) (ok : x.cur.Valid v.words) (hx : x.value < B) :
    let z := v.read i x.cur 1
    (withSign v t a b).bits r =
      pairBits (reviewDraw v i k x z) (Input.signed x.value (decide (z.value ≠ 0))) := by
  have hc : b.cur.view r = x.cur := congrArg Draw.cur hb
  have q := pull_eq h tape b.cur (lit 1) (by rw [hc];exact ok) (by rw [read_lit];decide)
  rw [hc,read_lit] at q
  apply Word.shareThree_eq
  intro E s z y data hz hy hd
  rw [Word.bits_cat,bits_low,ha,Fetch.pack_eq,hb] at hd
  obtain ⟨hk,hm⟩ := Word.split_bits hd
  have ke := Word.scalar hk (by omega)
  have xe := fetch_eq h (d:=x) ⟨ok,hx.trans (by decide)⟩ hm
  have fit := read_fits v i ok (by decide : 1 ≤ 64)
  have ze := fetch_eq h fit (hz.trans q)
  have ev : (fetch z).value.read s = (v.read i x.cur 1).value := congrArg Draw.value ze
  have ex : (fetch (Word.lower 64 drawWidth data)).value.read s = x.value :=
    congrArg Draw.value xe
  have test := review_eq (k:=k) h (tape.copy hy) _ _ _ ke xe ze limit hx fit.1
  simp only [Word.bits_cat,test,bits_low,signed_eq,Flag.test_inv,NatWire.test_eq,
    ev,ex,read_lit,← decide_not,pairBits,ne_eq]

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample.Nand
