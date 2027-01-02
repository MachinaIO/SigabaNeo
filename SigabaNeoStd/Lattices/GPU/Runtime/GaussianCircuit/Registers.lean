import SigabaNeoStd.Lattices.GPU.Runtime.GaussianCircuit.Machine
import SigabaNeoStd.Circuit.Unsigned.Fields

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample.Nand
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

open Sample
local notation "B" => (2^64 : ℕ)
local notation "D" => (B*B)


open NatWire Word
abbrev posWidth := 64+(6+64)
abbrev drawWidth := posWidth+(128+1)
abbrev stateWidth := drawWidth+(64+(128+1))

def posBits (p : Cursor) : BitVec posWidth :=
  BitVec.ofNat 64 p.used ++ (BitVec.ofNat 6 p.avail ++ BitVec.ofNat 64 p.buffer)

def drawBits (r : Draw) : BitVec drawWidth :=
  posBits r.cur ++ (BitVec.ofNat 128 r.value ++ BitVec.ofNat 1 r.ok.toNat)

def stateBits (s : State) : BitVec stateWidth :=
  drawBits s.result ++ (BitVec.ofNat 64 s.index ++
    (BitVec.ofNat 128 s.rem ++ BitVec.ofNat 1 s.frac.toNat))

structure Position (C : Context) where
  used : NatWire C
  avail : NatWire C
  buffer : NatWire C

structure Fetch (C : Context) where
  value : NatWire C
  cur : Position C
  ok : Flag C

structure Registers (C : Context) where
  result : Fetch C
  index : NatWire C
  rem : NatWire C
  frac : Flag C

variable {C : Context} {v : Input} {r : C.Input}

def Position.view (p : Position C) (r : C.Input) : Cursor :=
  ⟨p.used.read r,p.avail.read r,p.buffer.read r⟩

def Position.pack (p : Position C) : Word C posWidth :=
  (p.used.low 64).cat ((p.avail.low 6).cat (p.buffer.low 64))

def position (z : Word C posWidth) : Position C :=
  let tail := lower 64 (6+64) z
  ⟨ofWord (upper 64 (6+64) z),ofWord (upper 6 64 tail),ofWord (lower 6 64 tail)⟩

@[simp] theorem Position.pack_eq (p : Position C) (r : C.Input) :
    p.pack.bits r = posBits (p.view r) := by
  simp only [pack,bits_cat,bits_low,view,posBits]

theorem position_eq {p : Cursor} {z : Word C posWidth}
    (h : Valid v) (ok : p.Valid v.words) (hz : z.bits r = posBits p) :
    (position z).view r = p := by
  obtain ⟨hu,tail⟩ := split_bits (m:=64) (n:=6+64) hz
  obtain ⟨ha,hb⟩ := split_bits tail
  rw [position,Position.view]
  dsimp only
  rw [scalar hu (ok.used.trans_lt h.words),scalar ha ok.avail,scalar hb ok.buffer]

def Fetch.view (z : Fetch C) (r : C.Input) : Draw :=
  ⟨z.value.read r,z.cur.view r,z.ok.test r⟩

def Fetch.pack (z : Fetch C) : Word C drawWidth :=
  z.cur.pack.cat ((z.value.low 128).cat ((bit z.ok).low 1))

def fetch (z : Word C drawWidth) : Fetch C :=
  let tail := lower posWidth (128+1) z
  ⟨ofWord (upper 128 1 tail),position (upper posWidth (128+1) z),(lower 128 1 tail).asFlag⟩

@[simp] theorem Fetch.pack_eq (z : Fetch C) (r : C.Input) :
    z.pack.bits r = drawBits (z.view r) := by
  simp only [pack,bits_cat,bits_low,Position.pack_eq,read_bit,view,drawBits]

def FitsDraw (v : Input) (d : Draw) := d.cur.Valid v.words ∧ d.value < D

theorem fetch_eq {d : Draw} {z : Word C drawWidth} (h : Valid v) (ok : FitsDraw v d)
    (hz : z.bits r = drawBits d) : (fetch z).view r = d := by
  obtain ⟨hc,tail⟩ := split_bits (m:=posWidth) (n:=128+1) hz
  obtain ⟨ha,hb⟩ := split_bits tail
  rw [fetch,Fetch.view]
  dsimp only
  rw [scalar ha ok.2,position_eq h ok.1 hc,asFlag_eq hb]

def Registers.view (z : Registers C) (r : C.Input) : State :=
  ⟨z.result.cur.view r,z.index.read r,z.result.value.read r,z.rem.read r,z.frac.test r,z.result.ok.test r⟩

def Registers.pack (z : Registers C) : Word C stateWidth :=
  z.result.pack.cat ((z.index.low 64).cat ((z.rem.low 128).cat ((bit z.frac).low 1)))

def registers (z : Word C stateWidth) : Registers C :=
  let tail := lower drawWidth (64+(128+1)) z
  let last := lower 64 (128+1) tail
  ⟨fetch (upper drawWidth (64+(128+1)) z),ofWord (upper 64 (128+1) tail),
    ofWord (upper 128 1 last),(lower 128 1 last).asFlag⟩

@[simp] theorem Registers.pack_eq (z : Registers C) (r : C.Input) :
    z.pack.bits r = stateBits (z.view r) := by
  simp only [pack,bits_cat,bits_low,Fetch.pack_eq,read_bit,stateBits]
  rfl

theorem registers_eq {s : State} {z : Word C stateWidth} (h : Valid v) (ok : s.Fits v)
    (hz : z.bits r = stateBits s) : (registers z).view r = s := by
  obtain ⟨hd,tail⟩ := split_bits (m:=drawWidth) (n:=64+(128+1)) hz
  obtain ⟨hn,rest⟩ := split_bits tail
  obtain ⟨hm,hf⟩ := split_bits rest
  have e := fetch_eq h (d:=s.result) ⟨ok.1,ok.2.2.1⟩ hd
  have hr : s.rem < 2^128 := by have := h.denom.2; have := ok.2.2.2; omega
  rw [registers,Registers.view]
  dsimp only
  rw [scalar hn ok.2.1,scalar hm hr,asFlag_eq hf]
  exact congrArg (fun d : Draw ↦ State.mk d.cur s.index d.value s.rem s.frac d.ok) e

def Registers.ask (index value : NatWire C) (p : Position C) : Registers C :=
  ⟨⟨value,p,.lit true⟩,index,lit 0,.lit false⟩

def Registers.compareAt (index value rem : NatWire C) (p : Position C) (ok : Flag C) : Registers C :=
  ⟨⟨value,p,ok⟩,index,rem,.lit true⟩

def Registers.stop (d : Fetch C) : Registers C := ⟨d,lit 0,lit 0,.lit false⟩

@[simp] theorem ask_view (n k : NatWire C) (p : Position C) (r : C.Input) :
    (Registers.ask n k p).view r = ask (n.read r) (k.read r) (p.view r) := by
  simp only [Registers.view,Registers.ask,read_lit,Flag.test_lit,ask]

@[simp] theorem compare_view (n k a : NatWire C) (p : Position C) (ok : Flag C) (r : C.Input) :
    (Registers.compareAt n k a p ok).view r =
      compareAt (n.read r) (k.read r) (a.read r) (p.view r) (ok.test r) := rfl

@[simp] theorem stop_view (d : Fetch C) (r : C.Input) :
    (Registers.stop d).view r = stop (d.view r) := by
  simp only [Registers.view,Registers.stop,read_lit,Flag.test_lit,stop,Fetch.view]

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample.Nand
