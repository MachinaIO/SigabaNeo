import SigabaNeoStd.Lattices.GPU.Runtime.DecodeSelect
import SigabaNeoStd.Lattices.GPU.Runtime.Lanes

/-!
# Runtime selection on a word array

The selector has one flag byte per group of words. All four extents, the
modulus table and the flag stride come from the launch. Each lane in the
rounded-up grid visits at most one word, including in the final partial CTA.
-/

namespace SigabaNeo.Lattices.GPU.Runtime.Select
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open PtxSym.Pointwise (index)
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000
set_option autoImplicit false

structure Shape where
  rows : ℕ
  cols : ℕ
  degree : ℕ
  moduli : List UInt64
  stride : ℕ

def Shape.count (p : Shape) := p.rows * p.cols * p.degree * p.moduli.length

structure Shape.Valid (p : Shape) : Prop where
  pos : 0 < p.count
  limit : p.count ≤ (2^31-1)*256
  stride_pos : 0 < p.stride
  divides : p.stride ∣ p.count

structure Data where
  flag : ℕ → Bool
  words : Bool → ℕ → UInt64

def Shape.params (p : Shape) : List UInt64 :=
  [u p.rows, u p.cols, u p.degree, u p.moduli.length, 8] ++ p.moduli ++ [u p.stride]

def Shape.flags (p : Shape) (a : Data) : ByteArray :=
  ⟨Array.ofFn (fun i : Fin (p.count/p.stride) => if a.flag i then 1 else 0)⟩

def Shape.inputs (p : Shape) (a : Data) : Fin 3 → ByteArray :=
  ![p.flags a, ofWords p.count (a.words true), ofWords p.count (a.words false)]

def Shape.output (p : Shape) (a : Data) (i : ℕ) := a.words (a.flag (i/p.stride)) i

abbrev Layout := PtxHeapLayout 3 1
abbrev code := select_kernel.body

abbrev Device (p : Shape) (P : Machine (Pointwise.Id p.count)) (L : Layout) (a : Data) :=
  Pointwise.LaunchDevice P code L p.params (p.inputs a) Lanes.entryRegs

variable {p : Shape} {P : Machine (Pointwise.Id p.count)} {t : Pointwise.Id p.count}
  {L : Layout} {a : Data} {s : Thread} {i : ℕ} {M N : Mem}

theorem Shape.Valid.small (h : p.Valid) : p.count < 2^60 :=
  lt_of_le_of_lt h.limit (by decide)

theorem Shape.Valid.moduli (h : p.Valid) : p.moduli.length < 2^60 := by
  apply lt_of_le_of_lt _ h.small
  apply Nat.le_mul_of_pos_left
  by_contra! zero
  have pos := h.pos
  simp only [Shape.count, Nat.eq_zero_of_le_zero zero, Nat.zero_mul, lt_self_iff_false] at pos

theorem Shape.Valid.stride (h : p.Valid) : p.stride < 2^64 :=
  lt_of_le_of_lt (Nat.le_of_dvd h.pos h.divides) (h.small.trans (by decide))

def guardRegs (p : Shape) (L : Layout) (i : ℕ) : SymRegs :=
  [(23,if p.count ≤ i then 1 else 0), (16,u i), (22,u p.count),
   (9,u p.moduli.length), (8,u L.paramsAddr), (7,u L.inViewsDescAddr),
   (6,u L.outViewsDescAddr), (12,256), (3,u (Grid.blocksFor p.count).toNat)]

theorem boot (D : Device p P L a) (ok : p.Valid) (t : Pointwise.Id p.count) :
    ∃ z, Lane P t (ro 1) P.init N (P.env t).start z blank ∧
      Abs z 20 (guardRegs p L (index t)) := by
  have he := Lanes.laneIndex t
  have len : u p.cols * u p.rows * u p.degree * u p.moduli.length = u p.count := by
    simp only [← UInt64.ofNat_mul, Shape.count, Nat.mul_comm p.cols p.rows]
  have cmp : (if (u p.cols * u p.rows * u p.degree * u p.moduli.length).toNat ≤
      (wide (u t.1) 256 + low32 (u t.2)).toNat then (1 : UInt64) else 0) =
      (if p.count ≤ index t then 1 else 0) := by
    rw [he, len, toNat_ofNat_lt (ok.small.trans (by decide)),
      toNat_ofNat_lt ((Pointwise.index_lt ok.limit t).trans (by decide))]
  have v := D.view t
  exact straight (D.start t) (D.codeEq t) (D.window t) 20
    [u L.paramsAddr,u L.inViewsDescAddr,u L.outViewsDescAddr,u p.moduli.length,
      u p.cols,u p.rows,u p.degree] (guardRegs p L (index t)) rfl
    ⟨v.p0,v.p1,v.p2,v.scalar 3 (by simp [Shape.params]),v.scalar 1 (by simp [Shape.params]),
      v.scalar 0 (by simp [Shape.params]),v.scalar 2 (by simp [Shape.params]),
      congrArg some cmp,congrArg some he,congrArg some len,by live⟩

def keep (p : Shape) (L : Layout) (i : ℕ) : SymRegs :=
  [(16,u i),(22,u p.count),(31,u ((Grid.blocksFor p.count).toNat*256)),
   (7,u L.inViewsDescAddr),(32,u L.outViewsDescAddr)]

def narrow (x y : UInt64) : UInt64 :=
  if ((x ||| y) &&& 18446744069414584320) = 0 then 1 else 0

def divideRegs (p : Shape) (L : Layout) (i : ℕ) :=
  (60,narrow (u i) (u p.stride))::(57,u p.stride)::keep p L i

theorem dispatch (D : Device p P L a) (ok : p.Valid) (hi : i < p.count)
    (h : Abs s 20 (guardRegs p L i)) :
    ∃ z, Lane P t (ro 1) P.init N s z blank ∧ Abs z 67 (divideRegs p L i) := by
  have v := D.view t
  have test : (if p.count ≤ i then (1:UInt64) else 0) = 0 := ite_eq_right (by omega)
  have step := Lanes.step p.count
  have addr : u L.paramsAddr + shl64 (u p.moduli.length) 3 + u 40 =
      off (u L.paramsAddr) (8*(5+p.moduli.length)) := by
    unfold u
    rw [show (3:UInt64) = UInt64.ofNat 3 from rfl, shl64_ofNat ok.moduli,off_eq,
      UInt64.add_assoc, ← UInt64.ofNat_add, show 8*p.moduli.length+40 = 8*(5+p.moduli.length) by omega]
  obtain ⟨y,h₁,hy⟩ := straight (R := ro 1) (M := P.init) (N := N) h (D.codeEq t)
    (D.window t) 11 [8] ((26,off (u L.paramsAddr) (8*(5+p.moduli.length)))::keep p L i)
    rfl ⟨congrArg some test,v.scalar 4 (by simp [Shape.params]),rfl,congrArg some addr,
      rfl,rfl,congrArg some step,by live⟩
  obtain ⟨w,h₂,hw⟩ := branch (R := ro 1) (M := P.init) (N := N) hy (D.codeEq t)
    (g := none) (dest := 63) rfl rfl
  have last := v.scalar (5+p.moduli.length) (by simp [Shape.params]; omega)
  have eq : p.params[5+p.moduli.length]'(by simp [Shape.params]; omega) = u p.stride := by
    simp [Shape.params,Nat.add_comm 5,List.getElem_append_right]
  rw [eq] at last
  obtain ⟨z,h₃,hz⟩ := straight (R := ro 1) (M := P.init) (N := N) hw (D.codeEq t)
    (D.window t) 4 [u p.stride] (divideRegs p L i) rfl ⟨last,by live⟩
  exact ⟨z,h₁.before (h₂.before h₃),hz⟩

def flagRegs (p : Shape) (L : Layout) (i : ℕ) :=
  (61,u (i/p.stride))::keep p L i

/-- The generated code branches between 32-bit and 64-bit division. -/
theorem quotient (D : Device p P L a) (ok : p.Valid) (hi : i < p.count)
    (h : Abs s 67 (divideRegs p L i)) :
    ∃ z, Lane P t (ro 1) M N s z blank ∧ Abs z 74 (flagRegs p L i) := by
  have di : i < 2^64 := hi.trans (ok.small.trans (by decide))
  have pos : 0 < (u p.stride).toNat := by rw [toNat_ofNat_lt ok.stride]; exact ok.stride_pos
  have eq : u i / u p.stride = u (i/p.stride) := (UInt64.ofNat_div di ok.stride).symm
  by_cases small : ((u i ||| u p.stride) &&& 18446744069414584320) = 0
  · obtain ⟨h₁,h₂⟩ := (Grid.Index.high_mask _ _).mp small
    obtain ⟨_,r₁,s₁⟩ := taken (R := ro 1) (M := M) (N := N) h (D.codeEq t)
      (dest := 70) (p := 60) (v := 1) rfl
      (by simp only [divideRegs,narrow,small,↓reduceIte];rfl) (by decide)
    obtain ⟨_,r₂,s₂⟩ := straight (R := ro 1) (M := M) (N := N) s₁ (D.codeEq t)
      (D.window t) 2 [] ((63,u i)::(62,u p.stride)::keep p L i) rfl
      ⟨congrArg some ((low_iff _).mpr h₁),congrArg some ((low_iff _).mpr h₂),by live⟩
    obtain ⟨_,r₃,s₃⟩ := unsigned (R := ro 1) (M := M) (N := N) s₂ (D.codeEq t)
      true 32 64 63 62 (u i) (u p.stride) rfl rfl rfl h₁ h₂ pos
    obtain ⟨z,r₄,s₄⟩ := straight (R := ro 1) (M := M) (N := N) s₃ (D.codeEq t)
      (D.window t) 1 [] (flagRegs p L i) rfl
      ⟨congrArg some ((low_div _ _ h₁).trans eq),by live⟩
    exact ⟨z,r₁.before (r₂.before (r₃.before r₄)),s₄⟩
  · obtain ⟨_,r₁,s₁⟩ := fall (R := ro 1) (M := M) (N := N) h (D.codeEq t)
      (dest := 70) (p := 60) rfl (by simp only [divideRegs,narrow,small,↓reduceIte];rfl)
    obtain ⟨_,r₂,s₂⟩ := unsigned (R := ro 1) (M := M) (N := N) s₁ (D.codeEq t)
      true 64 61 16 57 (u i) (u p.stride) rfl rfl rfl (UInt64.toNat_lt _) (UInt64.toNat_lt _) pos
    obtain ⟨z,r₃,s₃⟩ := branch (R := ro 1) (M := M) (N := N) s₂ (D.codeEq t)
      (g := none) (dest := 74) rfl rfl
    refine ⟨z,r₁.before (r₂.before r₃),s₃.sub (Live.sub ?_)⟩
    exact ⟨congrArg some eq,by live⟩

def slot (b : Bool) : Fin 3 := if b then 1 else 2

theorem readFlag (D : Device p P L a) (ok : p.Valid) (hi : i < p.count) :
    Load (P.env t) (ro 1) P.init (.sp .global) 1
      (addPtr (L.inAddrs 0) (i/p.stride)).toNat (u (a.flag (i/p.stride)).toNat).toNat := by
  have lt : i/p.stride < p.count/p.stride := by
    rw [Nat.div_lt_iff_lt_mul ok.stride_pos,Nat.div_mul_cancel ok.divides]
    exact hi
  apply (D.view t).readAligned 0 1 _ (.inl rfl) (Nat.mod_one _)
  · change i/p.stride+1 ≤ (p.flags a).size
    simpa [Shape.flags,ByteArray.size] using lt
  · cases a.flag (i/p.stride) <;> decide
  · intro j hj
    have zero : j = 0 := by omega
    subst j
    change ((p.flags a).data.getD (i/p.stride) 0).toNat = _
    have hlen : i/p.stride < (p.flags a).data.size := by simpa [Shape.flags] using lt
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hlen,Option.getD_some]
    simp only [Shape.flags,Array.getElem_ofFn]
    cases a.flag (i/p.stride) <;> rfl

theorem readWord (D : Device p P L a) (hi : i < p.count) (b : Bool) :
    Load (P.env t) (ro 1) P.init (.sp .global) 8
      (addPtr (L.inAddrs (slot b)) (8*i)).toNat (a.words b i).toNat := by
  have hs : p.inputs a (slot b) = ofWords p.count (a.words b) := by cases b <;> rfl
  apply (D.view t).read (slot b) 8 (8*i) (.inr rfl) (by omega)
  · rw [hs,ofWords_size]; omega
  · exact UInt64.toNat_lt _
  · rw [hs]
    exact fun j hj => ofWords_byte _ hi hj

def pointerRegs (p : Shape) (L : Layout) (i : ℕ) (b : Bool) : SymRegs :=
  [(73,u (L.inAddrs (slot b))),(75,u (L.outAddrs 0)),(76,u (8*i)),
   (16,u i),(22,u p.count),(31,u ((Grid.blocksFor p.count).toNat*256))]

theorem pointers (D : Device p P L a) (ok : p.Valid) (hi : i < p.count)
    (h : Abs s 74 (flagRegs p L i)) :
    ∃ z, Lane P t (ro 1) P.init N s z blank ∧
      Abs z 86 (pointerRegs p L i (a.flag (i/p.stride))) := by
  have v := D.view t
  have rd := readFlag (t := t) D ok hi
  have sh : shl64 (u i) 3 = u (8*i) := shl64_ofNat (hi.trans ok.small)
  generalize a.flag (i/p.stride) = b at rd ⊢
  have view : Load (P.env t) (ro 1) P.init (.sp .global) 8
      (u L.inViewsDescAddr + (if (if (u b.toNat).toNat % 2^16 = 0 then
          (1:UInt64) else 0) = 0 then u 16 else u 32)).toNat (u (L.inAddrs (slot b))).toNat := by
    cases b
    · exact v.input 2
    · exact v.input 1
  exact straight h (D.codeEq t) (D.window t) 12
    [u (L.inAddrs 0),u b.toNat,u (L.inAddrs (slot b)),u (L.outAddrs 0)]
    (pointerRegs p L i b) rfl ⟨v.input 0,rd,view,v.output 0,rfl,rfl,congrArg some sh,by live⟩

theorem store (D : Device p P L a) (ok : p.Valid) (hi : i < p.count)
    (h : Abs s 86 (pointerRegs p L i (a.flag (i/p.stride)))) :
    ∃ z, Pointwise.Run P t (p.output a) s z (Pointwise.write p.count i) ∧ Abs z 93 [] := by
  have rd := readWord (t := t) D hi (a.flag (i/p.stride))
  have wr := write64 (D.view t) (outs := Pointwise.result p.count (p.output a))
    (status := 0) (base := P.init) (f := p.output a) 0 rfl rfl hi
  have check := Lanes.stop ok.limit hi
  rw [← Pointwise.active hi]
  exact block h (D.codeEq t) (D.window t) 7 [p.output a i] [bytes 6 (8*i) 8] []
    rfl (by rw [Pointwise.active hi];exact Pointwise.free p.count i) ⟨rd,wr,congrArg some check,trivial⟩

theorem lane (D : Device p P L a) (ok : p.Valid) (t : Pointwise.Id p.count) :
    Pointwise.Finished P t (p.output a) := by
  let N := results P.init 0 (Pointwise.result p.count (p.output a))
  obtain ⟨_,r₁,h₁⟩ := boot (N := N) D ok t
  by_cases hi : index t < p.count
  · obtain ⟨_,r₂,h₂⟩ := dispatch (t := t) (N := N) D ok hi h₁
    obtain ⟨_,r₃,h₃⟩ := quotient (t := t) (M := P.init) (N := N) D ok hi h₂
    obtain ⟨_,r₄,h₄⟩ := pointers (t := t) (N := N) D ok hi h₃
    obtain ⟨_,r₅,h₅⟩ := store (t := t) D ok hi h₄
    exact Pointwise.done (r₁.before (r₂.before (r₃.before (r₄.before r₅)))) h₅ (D.codeEq t) rfl
  · have stop : (if p.count ≤ index t then (1:UInt64) else 0) = 1 := ite_eq_left (by omega)
    obtain ⟨_,r₂,h₂⟩ := taken (R := ro 1) (M := P.init) (N := N) h₁ (D.codeEq t)
      (dest := 93) (p := 23) (v := 1) rfl (congrArg some stop) (by decide)
    refine Pointwise.done ?_ h₂ (D.codeEq t) rfl
    rw [Pointwise.idle hi]
    exact r₁.before r₂

/-- All interleavings, legal placements and initial values of the output buffer. -/
theorem terminates (p : Shape) (a : Data) (ok : p.Valid) :
    Block.semantics.Terminates select_prog (some (Grid.config (Grid.blocksFor p.count)))
      p.params 3 1 (p.inputs a) (fun _ => 8) ByteArray.empty (Pointwise.sizes p.count)
      (fun _ => 8) 0 [] 0 (Pointwise.result p.count (p.output a)) :=
  Pointwise.terminatesOfStart (name := "lattice_rt_select") («entry» := Lanes.entryRegs)
    ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩ (Lanes.starts rfl p.count) rfl ok.pos ok.limit (fun d => lane d ok)

end SigabaNeo.Lattices.GPU.Runtime.Select
