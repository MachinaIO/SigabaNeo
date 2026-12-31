import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixOutputSteps

/-!
# Instructions 1292 to 1369 of raw_matrix_mul_kernel: the output word

After the barrier the first lane of each group of four adds the partial residues
its three neighbours left in the shared tile to its own, optionally adds the word
of an addend matrix, and stores the sum through the destination view.

| lines | instructions |
| --- | --- |
| 1292..1293 | the accumulate flag |
| 1294..1315 | the three shared partials and their modular sums |
| 1316..1317 | the test of the accumulate flag |
| 1318..1345 | the addend view, its word and the last modular sum |
| 1346..1365 | the destination view, read below a pointer past its base |
| 1366..1369 | the store and the exit |

Every load precedes the store, so the destination may be the addend itself.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R W : WriteSet} {M N : Mem}
  {s : Thread} {p k lane limb row col a b c d x add : ℕ}

set_option hygiene false in
local macro "live" : tactic => `(tactic| repeat first | exact trivial | refine ⟨rfl,?_⟩)

/-- The registers the output block reads on entry to line 1292. -/
def outputs (limb k row col p a lane : ℕ) : SymRegs :=
  [(0,u limb),(23,u k),(30,u row),(35,u col),(41,u p),(60,u a),(966,u 1024),
    (968,u (8*lane))]

/-- The registers that stay live from the flag test to the store. Register 995 holds
the running sum. -/
def summed (x limb k row col p : ℕ) : SymRegs :=
  [(995,u x),(0,u limb),(23,u k),(30,u row),(35,u col),(41,u p)]

/-- Lines 1292 to 1316: the sum of the four partials arrives in register 995 and the
negated accumulate flag in register 996. -/
theorem partials (acc : Bool) (hc : (P.env t).code = raw_matrix_mul_kernel.body)
    (hw : (P.env t).window = 0) (hp : p < 2^31) (hlane : lane < 64)
    (ha : a < p) (hb : b < p) (hcp : c < p) (hd : d < p)
    (flag : Load (P.env t) R M (.sp .param) 1 2883584 acc.toNat)
    (loadB : Load (P.env t) R M (.sp .shared) 8 (1024+8*lane+512) b)
    (loadC : Load (P.env t) R M (.sp .shared) 8 (1024+8*lane+1024) c)
    (loadD : Load (P.env t) R M (.sp .shared) 8 (1024+8*lane+1536) d)
    (h : Abs s 1292 (outputs limb k row col p a lane)) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 1317 ((996,if acc then 0 else 1) :: summed ((a+b+c+d)%p) limb k row col p) := by
  have p0 : 0 < p := by omega
  have wide {n : ℕ} (hn : n < p) : (u n).toNat = n := toNat_ofNat_lt (by omega)
  have flag : Load (P.env t) R M (.sp .param) 1 (u 2883584).toNat (u acc.toNat).toNat := by
    rw [flag_toNat]
    exact flag
  rw [← slot hlane 512 (by decide), ← wide hb] at loadB
  rw [← slot hlane 1024 (by decide), ← wide hcp] at loadC
  rw [← slot hlane 1536 (by decide), ← wide hd] at loadD
  obtain ⟨m₁,l₁,h₁⟩ := ldVia (N := N) h hc hw flag rfl rfl 0
    ((973,u acc.toNat) :: outputs limb k row col p a lane) _ rfl rfl (by live)
  obtain ⟨m₂,l₂,h₂⟩ := widenFlag (R := R) (M := M) (N := N) acc h₁ hc hw rfl rfl
  obtain ⟨m₃,l₃,h₃⟩ := arith (R := R) (M := M) (N := N) h₂ hc hw 1
    ((974,low32 (u 1024 + u (8*lane))) :: (973,u acc.toNat) ::
      outputs limb k row col p a lane) _ rfl rfl (by live)
  rw [tile hlane] at h₃
  obtain ⟨m₄,l₄,h₄⟩ := ldVia (N := N) h₃ hc hw loadB rfl rfl 6
    ((981,addMod (u b) (u a) (u p)) :: (974,u (1024+8*lane)) :: (973,u acc.toNat) ::
      outputs limb k row col p a lane) _ rfl rfl (by live)
  rw [addMod_eq hp hb ha] at h₄
  obtain ⟨m₅,l₅,h₅⟩ := ldVia (N := N) h₄ hc hw loadC rfl rfl 6
    ((988,addMod (u c) (u ((b+a)%p)) (u p)) :: (974,u (1024+8*lane)) :: (973,u acc.toNat) ::
      outputs limb k row col p a lane) _ rfl rfl (by live)
  rw [addMod_eq hp hcp (Nat.mod_lt _ p0), Nat.add_mod_mod] at h₅
  obtain ⟨z,lz,hz⟩ := ldVia (N := N) h₅ hc hw loadD rfl rfl 7
    ((996,if (u acc.toNat).toNat % 2^16 = (u 0).toNat % 2^16 then 1 else 0) ::
      (995,addMod (u d) (u ((c+(b+a))%p)) (u p)) :: outputs limb k row col p a lane)
    _ rfl rfl (by live)
  rw [flagTest, addMod_eq hp hd (Nat.mod_lt _ p0), Nat.add_mod_mod,
    show d+(c+(b+a)) = a+b+c+d from by omega] at hz
  exact ⟨z,l₁.before <| l₂.before <| l₃.before <| l₄.before <| l₅.before lz,
    hz.sub (Live.sub (by live))⟩

/-- Lines 1318 to 1345: word `k` of the addend cell joins the sum in register 995. -/
theorem addend (v : Parameters) (hc : (P.env t).code = raw_matrix_mul_kernel.body)
    (hw : (P.env t).window = 0) (hp : p < 2^31) (hlimb : limb < 2)
    (hx : x < p) (hadd : add < p)
    (reads : Reads (P.env t) R M (1048576+48*limb) v)
    (load : Load (P.env t) R M .generic 4 (v.atCell row col k) add)
    (h : Abs s 1318 (summed x limb k row col p)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 1346 (summed ((add+x)%p) limb k row col p) := by
  have hb : 1048576+48*limb+40 < 2^64 := by omega
  have word : Load (P.env t) R M .generic 4
      (off (v.rowStep * u row + v.address + v.colStep * u col + v.stride * u k) 0).toNat
      (u add).toNat := by
    rw [toNat_ofNat_lt (by omega)]
    exact load
  obtain ⟨r₁,r₂,r₃,r₄,r₅⟩ := reads
  rw [← ahead hb 8 (by decide)] at r₁
  have r₂ : Load (P.env t) R M (.sp .param) 8 (off (u (1048576+48*limb)) 0).toNat
      v.address.toNat := by
    rw [ahead hb 0 (by decide)]
    exact r₂
  rw [← ahead hb 16 (by decide)] at r₃
  rw [← ahead hb 24 (by decide)] at r₄
  rw [← ahead hb 32 (by decide)] at r₅
  obtain ⟨m₀,l₀,h₀⟩ := arith (R := R) (M := M) (N := N) h hc hw 5
    ((1001,u 1048576 + low32 (u limb) * u 48) :: summed x limb k row col p) _ rfl rfl
    (by live)
  rw [view 1048576 (by omega)] at h₀
  obtain ⟨m₁,l₁,h₁⟩ := ldVia (N := N) h₀ hc hw r₁ rfl rfl 1
    ((1003,v.rowStep * u row) :: (1001,u (1048576+48*limb)) :: summed x limb k row col p)
    _ rfl rfl (by live)
  obtain ⟨m₂,l₂,h₂⟩ := ldVia (N := N) h₁ hc hw r₂ rfl rfl 1
    ((1005,v.rowStep * u row + v.address) :: (1001,u (1048576+48*limb)) ::
      summed x limb k row col p) _ rfl rfl (by live)
  obtain ⟨m₃,l₃,h₃⟩ := ldVia (N := N) h₂ hc hw r₃ rfl rfl 2
    ((1008,v.rowStep * u row + v.address + v.colStep * u col) ::
      (1001,u (1048576+48*limb)) :: summed x limb k row col p) _ rfl rfl (by live)
  obtain ⟨m₄,l₄,h₄⟩ := ldVia (N := N) h₃ hc hw r₄ rfl rfl 2
    ((1011,v.rowStep * u row + v.address + v.colStep * u col + v.stride * u k) ::
      (1001,u (1048576+48*limb)) :: summed x limb k row col p) _ rfl rfl (by live)
  obtain ⟨m₅,l₅,h₅⟩ := ldVia (N := N) h₄ hc hw (v := 4) r₅ rfl rfl 1
    ((1013,1) ::
      (1011,v.rowStep * u row + v.address + v.colStep * u col + v.stride * u k) ::
      summed x limb k row col p) _ rfl rfl (by live)
  obtain ⟨m₆,l₆,h₆⟩ := taken (R := R) (M := M) (N := N) h₅ hc (v := 1) rfl rfl (by decide)
  obtain ⟨m₇,l₇,h₇⟩ := ldVia (N := N) h₆ hc hw word rfl rfl 0
    ((1014,u add) :: summed x limb k row col p) _ rfl rfl (by live)
  obtain ⟨m₈,l₈,h₈⟩ := branch (R := R) (M := M) (N := N) h₇ hc (g := none) rfl rfl
  obtain ⟨z,lz,hz⟩ := arith (R := R) (M := M) (N := N) h₈ hc hw 6
    [(995,addMod (u add) (u x) (u p)),(0,u limb),(23,u k),(30,u row),(35,u col),(41,u p)]
    _ rfl rfl (by live)
  rw [addMod_eq hp hadd hx] at hz
  exact ⟨z,l₀.before <| l₁.before <| l₂.before <| l₃.before <| l₄.before <| l₅.before <|
    l₆.before <| l₇.before <| l₈.before lz,hz⟩

/-- Lines 1346 to 1369: the sum in register 995 is stored to word `k` of the
destination cell and the lane exits. The store reads nothing, so the lane that
performs it has an empty read set. -/
private theorem storeResult (v : Parameters) (hc : (P.env t).code = raw_matrix_mul_kernel.body)
    (hw : (P.env t).window = 0) (hp : p < 2^31) (hlimb : limb < 2) (hx : x < p)
    (reads : Reads (P.env t) R M (786432+48*limb) v)
    (store : Store (P.env t) N .generic 4 (v.atCell row col k) x W)
    (h : Abs s 1346 (summed x limb k row col p)) :
    ∃ y, Lane P t R M N s y W ∧ y.pc = (P.env t).code.length ∧ y.fault = false := by
  have hb : 786432+48*limb+40 < 2^64 := by omega
  have store : Store (P.env t) N .generic 4
      (off (v.rowStep * u row + v.address + v.colStep * u col + v.stride * u k) 0).toNat
      (u x).toNat W := by
    rw [toNat_ofNat_lt (by omega)]
    exact store
  obtain ⟨r₁,r₂,r₃,r₄,r₅⟩ := reads
  rw [← back (i := 8) (j := 32) hb rfl] at r₁
  have r₂ : Load (P.env t) R M (.sp .param) 8 (u (786432+48*limb+40) - u 40).toNat
      v.address.toNat := by
    rw [back (i := 0) hb rfl]
    exact r₂
  rw [← back (i := 16) (j := 24) hb rfl] at r₃
  rw [← back (i := 24) (j := 16) hb rfl] at r₄
  rw [← back (i := 32) (j := 8) hb rfl] at r₅
  obtain ⟨m₀,l₀,h₀⟩ := arith (R := R) (M := M) (N := N) h hc hw 6
    ((1025,u 786432 + low32 (u limb) * u 48 + u 40) :: summed x limb k row col p) _ rfl rfl
    (by live)
  rw [view 786432 (by omega), ← UInt64.ofNat_add] at h₀
  obtain ⟨m₁,l₁,h₁⟩ := ldVia (N := N) h₀ hc hw r₁ rfl rfl 1
    ((1027,v.rowStep * u row) :: (1025,u (786432+48*limb+40)) ::
      summed x limb k row col p) _ rfl rfl (by live)
  obtain ⟨m₂,l₂,h₂⟩ := ldVia (N := N) h₁ hc hw r₂ rfl rfl 1
    ((1029,v.rowStep * u row + v.address) :: (1025,u (786432+48*limb+40)) ::
      summed x limb k row col p) _ rfl rfl (by live)
  obtain ⟨m₃,l₃,h₃⟩ := ldVia (N := N) h₂ hc hw r₃ rfl rfl 2
    ((1032,v.rowStep * u row + v.address + v.colStep * u col) ::
      (1025,u (786432+48*limb+40)) :: summed x limb k row col p) _ rfl rfl (by live)
  obtain ⟨m₄,l₄,h₄⟩ := ldVia (N := N) h₃ hc hw r₄ rfl rfl 2
    ((1035,v.rowStep * u row + v.address + v.colStep * u col + v.stride * u k) ::
      (1025,u (786432+48*limb+40)) :: summed x limb k row col p) _ rfl rfl (by live)
  obtain ⟨m₅,l₅,h₅⟩ := ldVia (N := N) h₄ hc hw (v := 4) r₅ rfl rfl 1
    ((1037,1) ::
      (1035,v.rowStep * u row + v.address + v.colStep * u col + v.stride * u k) ::
      summed x limb k row col p) _ rfl rfl (by live)
  obtain ⟨m₆,l₆,h₆⟩ := taken (R := R) (M := M) (N := N) h₅ hc (v := 1) rfl rfl (by decide)
  have now : (P.env t).code[m₆.pc]? = some (none,.st .weak .generic 4
      (.disp 1035 64 (Int.ofNat 0)) [.reg 995]) := by
    rw [hc,h₆.2.1]
    rfl
  have put : Lane P t blank M N m₆ m₆.adv W :=
    Lane.store h₆.1 now (src_ok h₆ hw (x := off _ 0) rfl) (src_ok h₆ hw (x := u x) rfl) store
  have h₇ : Abs m₆.adv 1367 ((1037,1) ::
      (1035,v.rowStep * u row + v.address + v.colStep * u col + v.stride * u k) ::
      summed x limb k row col p) := ⟨h₆.1,congrArg (·+1) h₆.2.1,h₆.2.2⟩
  obtain ⟨m₈,l₈,h₈⟩ := branch (R := blank) (M := M) (N := N) h₇ hc (g := none) rfl rfl
  have last : (P.env t).code[m₈.pc]? = some (none,.exit) := by
    rw [hc,h₈.2.1]
    rfl
  have leave := l₈.before (Lane.exit (R := blank) (M := M) (N := N) h₈.1 last)
  refine ⟨{m₈ with pc := (P.env t).code.length},?_,rfl,h₈.1⟩
  exact (l₀.before <| l₁.before <| l₂.before <| l₃.before <| l₄.before <| l₅.before l₆).publish
    (put.after leave fun _ _ h => h)

/-- Lines 1292 to 1369 of `raw_matrix_mul_kernel`. The lane adds the partials `b`, `c`
and `d` of the shared tile to its own partial `a`, adds word `k` of the addend cell
when the accumulate flag is set, stores the sum modulo `p` to word `k` of the
destination cell and exits. The addend is read before the store, so the written
bytes need not be disjoint from the bytes read. -/
theorem output (ad dst : Parameters) (acc : Bool)
    (hc : (P.env t).code = raw_matrix_mul_kernel.body) (hw : (P.env t).window = 0)
    (hp : p < 2^31) (hlane : lane < 64) (hlimb : limb < 2)
    (ha : a < p) (hb : b < p) (hcp : c < p) (hd : d < p) (hadd : add < p)
    (flag : Load (P.env t) R M (.sp .param) 1 2883584 acc.toNat)
    (loadB : Load (P.env t) R M (.sp .shared) 8 (1024+8*lane+512) b)
    (loadC : Load (P.env t) R M (.sp .shared) 8 (1024+8*lane+1024) c)
    (loadD : Load (P.env t) R M (.sp .shared) 8 (1024+8*lane+1536) d)
    (readAdd : acc = true → Reads (P.env t) R M (1048576+48*limb) ad)
    (loadAdd : acc = true → Load (P.env t) R M .generic 4 (ad.atCell row col k) add)
    (readDst : Reads (P.env t) R M (786432+48*limb) dst)
    (store : Store (P.env t) N .generic 4 (dst.atCell row col k)
      ((a+b+c+d+(if acc then add else 0))%p) W)
    (h : Abs s 1292 [(0,u limb),(23,u k),(30,u row),(35,u col),(41,u p),(60,u a),
      (966,u 1024),(968,u (8*lane))]) :
    ∃ y, Lane P t R M N s y W ∧ y.pc = (P.env t).code.length ∧ y.fault = false := by
  have p0 : 0 < p := by omega
  obtain ⟨m,l,hm⟩ := partials (R := R) (M := M) (N := N) acc hc hw hp hlane ha hb hcp hd
    flag loadB loadC loadD h
  cases acc
  · obtain ⟨n,ln,hn⟩ := taken (R := R) (M := M) (N := N) hm hc (v := 1) rfl rfl (by decide)
    obtain ⟨y,ly,hy⟩ := storeResult (R := R) (M := M) (N := N) dst hc hw hp hlimb
      (Nat.mod_lt _ p0) readDst store (hn.sub (Live.sub (by live)))
    exact ⟨y,l.before (ln.before ly),hy⟩
  · obtain ⟨n,ln,hn⟩ := fall (R := R) (M := M) (N := N) hm hc rfl rfl
    obtain ⟨o,lo,ho⟩ := addend (R := R) (M := M) (N := N) ad hc hw hp hlimb
      (Nat.mod_lt _ p0) hadd (readAdd rfl) (loadAdd rfl) (hn.sub (Live.sub (by live)))
    rw [Nat.add_mod_mod, Nat.add_comm add] at ho
    obtain ⟨y,ly,hy⟩ := storeResult (R := R) (M := M) (N := N) dst hc hw hp hlimb
      (Nat.mod_lt _ p0) readDst store ho
    exact ⟨y,l.before (ln.before (lo.before ly)),hy⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
