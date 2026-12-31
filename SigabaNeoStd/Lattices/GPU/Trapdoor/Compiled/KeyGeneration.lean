import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformPayload
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformSecret
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.KeyProducts
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RootHandoff

/-!
# Compiled generation of a public key and its trapdoor on a circuit tape

The eleven launches of trap_gen reuse the left row and the secret
written by the uniform sampler. The host reads the status only after generating
the caches. A failed rejection window still produces valid operands for
those launches. Its failure is never turned into a usable key.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Keygen
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib Transform Gates SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile
open Maximum (touches)

noncomputable section

variable {key coins : Buffer} {R M : Mem} {heap : List Alloc}
  {pub : Public 31} {t : Secret 31} {out : Output}

/-- The forward transforms read their tables from the first launch and
their input words from the second one. -/
structure Sources (key : Buffer) (R M : Mem) (s : Ntt.Pair (31*136)) (a : Ntt.Batch 136)
    (lo hi left : Buffer) : Prop where
  secret : s.Layout true
  publicRow : a.Layout true 2013265921
  main : (Roots.origin key false true).Feeds R lo (s.start true) 8 2050 0 0
  aux : (Roots.origin key true true).Feeds R hi (s.start true) 8 2050 0 0
  publicTable : (Roots.origin key false true).Feeds R left (a.start true) 8 2050 0 0
  lower : Roots.Views lo true s.lo
  upper : Roots.Views hi true s.hi
  single : Roots.Views left true a.ports
  mainWords : key.Feeds M s.lo.src (s.start true) 4 (31*136*1024) 187408 0
  auxWords : key.Feeds M s.hi.src (s.start true) 4 (31*136*1024) 4504592 0
  leftWords : key.Feeds M a.ports.src (a.start true) 4 (136*1024) 16400 0

/-- Both views of the secret, the full public row and the Gram caches. -/
def Prepare (key : Buffer) (R M : Mem) (pub : Public 31) (t : Secret 31) (out : Output) :=
  ∀ (s : Ntt.Pair (31*136)) (a : Ntt.Batch 136) (lo hi left : Buffer),
    Sources key R M s a lo hi left →
    ∃ z, Result (Ntt.machine (31*136) 2 s.packed s.heap true) z ∧
      SecretWords s.lo.dst z.mem mainTable t ∧ SecretWords s.hi.dst z.mem auxTable t ∧
      ∃ y, Result (Ntt.machine 136 1 a.packed a.heap true) y ∧
        PublicProduct pub s.lo.dst z.mem a.ports.dst y.mem ∧
          GramProduct key R M pub t out s.lo.dst z.mem

theorem prepare (tables : Roots.Tables key R) (gen : Generated 2 pub t)
    (data : Uniform.Payload key M pub t) (flag : Published key M pub t out) :
    Prepare key R M pub t out := by
  intro s a lo hi left src
  obtain ⟨z,secret,main,aux⟩ := Uniform.secretTransforms gen data s
    (src.secret.ready tables src.main src.aux src.lower src.upper) src.mainWords src.auxWords
  obtain ⟨y,leftRun,words⟩ := Uniform.leftTransforms data a
    (src.publicRow.ready (a := false) tables src.publicTable src.single) src.leftWords
  exact ⟨z,secret,main,aux,y,leftRun,publicProduct gen main words,gramProduct tables gen flag main⟩

def Executes (key coins : Buffer) (roots uniform : List Alloc) (out : Output) :=
  Maximum.Executes (Roots.machine key.addr roots) (fun l => ∃ i, Roots.writes key i l)
    (fun z => Roots.Tables key z.mem ∧
      Maximum.Executes (Uniform.machine key coins uniform)
        (touches (Uniform.writes key) (Uniform.status key)) (fun y =>
          ∃ (pub : Public 31) (t : Secret 31), Generated 2 pub t ∧
            Prepare key z.mem y.mem pub t out))

/-- On every byte tape including those with an incomplete window. -/
theorem onBytes {roots : List Alloc} (fit : key.Fits roots 65600)
    (admit : (Roots.launch key.addr roots).Admits roots_kernel)
    {v : ByteArray} (h : Uniform.Input key coins heap (inputWords v)) :
    Executes key coins roots heap (Layout.trapGen 2 31 v) := by
  obtain ⟨d,hd,generated⟩ := Roots.tables fit admit
  rw [roots_ptx_decoded, Option.some.injEq] at hd
  subst d
  apply generated.map
  intro z tables
  refine ⟨tables,(Uniform.execute h).map ?_⟩
  intro y words
  obtain ⟨pub,t,gen,data,result⟩ :=
    Uniform.generated (w := 31) rfl (Uniform.filled words.1 words.2)
  refine ⟨pub,t,gen,prepare tables gen data ?_⟩
  intro dst N link
  rcases result with ⟨output,ok⟩ | ⟨output,bad⟩
  · exact .inl ⟨link.read (i := 0) (by decide) ok,output⟩
  · exact .inr ⟨link.read (i := 0) (by decide) bad,output⟩

/-- The joint key agrees with the NAND subcircuit on its bit tape. The
width argument keeps the size of the tape symbolic during reduction. -/
theorem trapdoor {w : ℕ} (hw : w = 31) {roots : List Alloc} (fit : key.Fits roots 65600)
    (admit : (Roots.launch key.addr roots).Admits roots_kernel)
    (x : SigabaNeo.Fixed.Env []) (r : BitVec (trapdoorSample 2 w).circuit.coins)
    (h : Uniform.Input key coins heap (inputWords (tapeBytes
      (r.cast (trapdoorSample_correct 2 (by omega : w ≤ 60)).coins).toFin))) :
    Executes key coins roots heap (cast (congrArg (fun n => Option (Public n × Secret n)) hw)
      (readKeyOutput ((trapdoorSample 2 w).circuit.run x r))) := by
  rw [trapdoorSample_read (by decide) (by rw [hw]; decide) (by omega)]
  generalize tapeBytes _ = v at h ⊢
  clear r
  subst w
  exact onBytes fit admit h

/-- Equality of the output laws includes aborts and the correlation
between the public and secret parts of every successful draw. -/
theorem distribution (x : SigabaNeo.Fixed.Env []) :
    (uniformCoinBytes (8*Layout.keyWords 31)).map (Layout.trapGen 2 31) =
      ((trapdoorSample 2 31).circuit.law x).map (readKeyOutput (w := 31)) :=
  (Layout.key_law 2 (by decide : 31 ≤ 60)).trans
    (trapdoorSample_law (by decide : 2 ≤ 2) (by decide : 2013265921 ≤ 2^31)
      (by decide : 31 ≤ 60) x).symm

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Keygen
