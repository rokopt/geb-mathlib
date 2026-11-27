module

public import Geb.Prototypes.Kernel.Reader
public import Geb.Prototypes.Kernel.Blake3Accelerate

/-! Generated from a Geb program by `bootstrap/stage1/lean.geb`. -/

@[expose] public section

open Geb.Kernel
open Geb.Kernel renaming Tree → T

namespace GebMirror.Blake3

def «Prelude.append» :=
  fun (x0 : _root_.List _root_.Geb.Kernel.Tree)
    (x1 : _root_.List _root_.Geb.Kernel.Tree) =>
    _root_.Geb.Kernel.Const.foldr
      (α := _root_.Geb.Kernel.Tree)
      (β := _root_.List _root_.Geb.Kernel.Tree)
      (fun (x2 : _root_.Geb.Kernel.Tree)
         (x3 : _root_.List _root_.Geb.Kernel.Tree) =>
        (x2 :: x3))
      x1
      x0

def «Prelude.length» :=
  fun (x0 : _root_.List _root_.Geb.Kernel.Tree) =>
    _root_.Geb.Kernel.Const.foldr
      (α := _root_.Geb.Kernel.Tree)
      (β := _root_.Geb.Kernel.Tree)
      (fun (_ : _root_.Geb.Kernel.Tree) (x2 : _root_.Geb.Kernel.Tree) =>
        _root_.Geb.Kernel.Const.add x2 (_root_.Geb.Kernel.leaf 1))
      (_root_.Geb.Kernel.leaf 0)
      x0

def «Prelude.reverse» :=
  fun (x0 : _root_.List _root_.Geb.Kernel.Tree) =>
    _root_.Geb.Kernel.Const.foldr
      (α := _root_.Geb.Kernel.Tree)
      (β := _root_.List _root_.Geb.Kernel.Tree →
        _root_.List _root_.Geb.Kernel.Tree)
      (fun (x1 : _root_.Geb.Kernel.Tree)
         (x2 : _root_.List _root_.Geb.Kernel.Tree →
           _root_.List _root_.Geb.Kernel.Tree)
         (x3 : _root_.List _root_.Geb.Kernel.Tree) =>
        x2 (x1 :: x3))
      (fun (x1 : _root_.List _root_.Geb.Kernel.Tree) => x1)
      x0
      ([] : _root_.List _root_.Geb.Kernel.Tree)

def «Prelude.reverseIter» :=
  fun (x0 : _root_.List _root_.Geb.Kernel.Tree) =>
    (_root_.Geb.Kernel.Const.iter
      (α := _root_.List _root_.Geb.Kernel.Tree ×
        _root_.List _root_.Geb.Kernel.Tree)
      (fun (x1 : _root_.List _root_.Geb.Kernel.Tree ×
           _root_.List _root_.Geb.Kernel.Tree) =>
        _root_.Geb.Kernel.Const.lcase
          (α := _root_.Geb.Kernel.Tree)
          (β := _root_.List _root_.Geb.Kernel.Tree ×
            _root_.List _root_.Geb.Kernel.Tree)
          (x1).1
          x1
          (fun (x2 : _root_.Geb.Kernel.Tree)
             (x3 : _root_.List _root_.Geb.Kernel.Tree) =>
            (x3, (x2 :: (x1).2))))
      (x0, ([] : _root_.List _root_.Geb.Kernel.Tree))
      (_root_.GebMirror.Blake3.«Prelude.length» x0)).2

def «Prelude.replicate» :=
  fun (x0 : _root_.Geb.Kernel.Tree) (x1 : _root_.Geb.Kernel.Tree) =>
    _root_.Geb.Kernel.Const.iter
      (α := _root_.List _root_.Geb.Kernel.Tree)
      (fun (x2 : _root_.List _root_.Geb.Kernel.Tree) => (x1 :: x2))
      ([] : _root_.List _root_.Geb.Kernel.Tree)
      x0

def «Prelude.single» :=
  fun (x0 : _root_.Geb.Kernel.Tree) =>
    (x0 :: ([] : _root_.List _root_.Geb.Kernel.Tree))

def «Prelude.some» :=
  fun (x0 : _root_.Geb.Kernel.Tree) =>
    _root_.Geb.Kernel.Const.node
      (_root_.Geb.Kernel.leaf 1)
      (_root_.GebMirror.Blake3.«Prelude.single» x0)

def «Prelude.none» := _root_.Geb.Kernel.leaf 0

def «Prelude.isSome» :=
  fun (x0 : _root_.Geb.Kernel.Tree) =>
    _root_.Geb.Kernel.Const.eq
      (_root_.Geb.Kernel.Const.label x0)
      (_root_.Geb.Kernel.leaf 1)

def «Prelude.get» :=
  fun (x0 : _root_.Geb.Kernel.Tree) =>
    _root_.Geb.Kernel.Const.child x0 (_root_.Geb.Kernel.leaf 0)

def «Prelude.and» :=
  fun (x0 : _root_.Geb.Kernel.Tree) (x1 : _root_.Geb.Kernel.Tree) =>
    if (x0).label ≠ 0 then x1 else _root_.Geb.Kernel.leaf 0

def «Prelude.or» :=
  fun (x0 : _root_.Geb.Kernel.Tree) (x1 : _root_.Geb.Kernel.Tree) =>
    if (x0).label ≠ 0 then _root_.Geb.Kernel.leaf 1 else x1

def «Prelude.at» :=
  fun (x0 : _root_.List _root_.Geb.Kernel.Tree)
    (x1 : _root_.Geb.Kernel.Tree) =>
    _root_.Geb.Kernel.Const.child
      (_root_.Geb.Kernel.Const.node (_root_.Geb.Kernel.leaf 0) x0)
      x1

def «Prelude.nth» :=
  fun (x0 : _root_.List _root_.Geb.Kernel.Tree)
    (x1 : _root_.Geb.Kernel.Tree) =>
    if (_root_.Geb.Kernel.Const.lt
      x1
      (_root_.GebMirror.Blake3.«Prelude.length» x0)).label ≠ 0 then
      _root_.GebMirror.Blake3.«Prelude.some» (_root_.GebMirror.Blake3.«Prelude.at» x0 x1)
    else
      _root_.GebMirror.Blake3.«Prelude.none»

def «Prelude.tail» :=
  fun (x0 : _root_.List _root_.Geb.Kernel.Tree) =>
    _root_.Geb.Kernel.Const.lcase
      (α := _root_.Geb.Kernel.Tree)
      (β := _root_.List _root_.Geb.Kernel.Tree)
      x0
      ([] : _root_.List _root_.Geb.Kernel.Tree)
      (fun (_ : _root_.Geb.Kernel.Tree)
         (x2 : _root_.List _root_.Geb.Kernel.Tree) =>
        x2)

def «Prelude.drop» :=
  fun (x0 : _root_.Geb.Kernel.Tree)
    (x1 : _root_.List _root_.Geb.Kernel.Tree) =>
    _root_.Geb.Kernel.Const.iter
      (α := _root_.List _root_.Geb.Kernel.Tree)
      _root_.GebMirror.Blake3.«Prelude.tail»
      x1
      x0

def «Prelude.digitsMsb» :=
  fun (x0 : _root_.Geb.Kernel.Tree)
    (x1 : _root_.Geb.Kernel.Tree)
    (x2 : _root_.Geb.Kernel.Tree) =>
    (_root_.Geb.Kernel.Const.iter
      (α := _root_.Geb.Kernel.Tree × _root_.List _root_.Geb.Kernel.Tree)
      (fun (x3 : _root_.Geb.Kernel.Tree ×
           _root_.List _root_.Geb.Kernel.Tree) =>
        (_root_.Geb.Kernel.Const.div (x3).1 x0,
          ((_root_.Geb.Kernel.Const.mod (x3).1 x0) :: (x3).2)))
      (x1, ([] : _root_.List _root_.Geb.Kernel.Tree))
      x2).2

def «Prelude.digitsLsb» :=
  fun (x0 : _root_.Geb.Kernel.Tree)
    (x1 : _root_.Geb.Kernel.Tree)
    (x2 : _root_.Geb.Kernel.Tree) =>
    _root_.GebMirror.Blake3.«Prelude.reverse»
      (_root_.GebMirror.Blake3.«Prelude.digitsMsb» x0 x1 x2)

def «Blake3.addw» :=
  fun (x0 : _root_.Geb.Kernel.Tree) (x1 : _root_.Geb.Kernel.Tree) =>
    _root_.Geb.Kernel.Const.mod
      (_root_.Geb.Kernel.Const.add x0 x1)
      (_root_.Geb.Kernel.leaf 4294967296)

def «Blake3.xor» :=
  fun (x0 : _root_.Geb.Kernel.Tree) (x1 : _root_.Geb.Kernel.Tree) =>
    (((_root_.Geb.Kernel.Const.iter
      (α := _root_.Geb.Kernel.Tree ×
        (_root_.Geb.Kernel.Tree ×
          (_root_.Geb.Kernel.Tree × _root_.Geb.Kernel.Tree)))
      (fun (x2 : _root_.Geb.Kernel.Tree ×
           (_root_.Geb.Kernel.Tree ×
             (_root_.Geb.Kernel.Tree × _root_.Geb.Kernel.Tree))) =>
        let x3 : _root_.Geb.Kernel.Tree := (x2).1;
        let x4 : _root_.Geb.Kernel.Tree := ((x2).2).1;
        let x5 : _root_.Geb.Kernel.Tree := (((x2).2).2).2;
        (_root_.Geb.Kernel.Const.div x3 (_root_.Geb.Kernel.leaf 2),
          (_root_.Geb.Kernel.Const.div x4 (_root_.Geb.Kernel.leaf 2),
            (_root_.Geb.Kernel.Const.add
              (((x2).2).2).1
              (_root_.Geb.Kernel.Const.mul
                x5
                (_root_.Geb.Kernel.Const.mod
                  (_root_.Geb.Kernel.Const.add
                    (_root_.Geb.Kernel.Const.mod x3 (_root_.Geb.Kernel.leaf 2))
                    (_root_.Geb.Kernel.Const.mod x4 (_root_.Geb.Kernel.leaf 2)))
                  (_root_.Geb.Kernel.leaf 2))),
              _root_.Geb.Kernel.Const.mul x5 (_root_.Geb.Kernel.leaf 2)))))
      (x0, (x1, (_root_.Geb.Kernel.leaf 0, _root_.Geb.Kernel.leaf 1)))
      (_root_.Geb.Kernel.leaf 32)).2).2).1

def «Blake3.rotr» :=
  fun (x0 : _root_.Geb.Kernel.Tree)
    (x1 : _root_.Geb.Kernel.Tree)
    (x2 : _root_.Geb.Kernel.Tree) =>
    _root_.Geb.Kernel.Const.add
      (_root_.Geb.Kernel.Const.div x0 x1)
      (_root_.Geb.Kernel.Const.mul (_root_.Geb.Kernel.Const.mod x0 x1) x2)

def «Blake3.pick» :=
  fun (x0 : _root_.List _root_.Geb.Kernel.Tree)
    (x1 : _root_.List _root_.Geb.Kernel.Tree) =>
    _root_.Geb.Kernel.Const.foldr
      (α := _root_.Geb.Kernel.Tree)
      (β := _root_.List _root_.Geb.Kernel.Tree)
      (fun (x2 : _root_.Geb.Kernel.Tree)
         (x3 : _root_.List _root_.Geb.Kernel.Tree) =>
        ((_root_.GebMirror.Blake3.«Prelude.at» x0 x2) :: x3))
      ([] : _root_.List _root_.Geb.Kernel.Tree)
      x1

def «Blake3.put» :=
  fun (x0 : _root_.List _root_.Geb.Kernel.Tree)
    (x1 : _root_.Geb.Kernel.Tree)
    (x2 : _root_.Geb.Kernel.Tree) =>
    (_root_.Geb.Kernel.Const.foldr
      (α := _root_.Geb.Kernel.Tree)
      (β := _root_.Geb.Kernel.Tree × _root_.List _root_.Geb.Kernel.Tree)
      (fun (x3 : _root_.Geb.Kernel.Tree)
         (x4 : _root_.Geb.Kernel.Tree × _root_.List _root_.Geb.Kernel.Tree) =>
        let x5 : _root_.Geb.Kernel.Tree := _root_.Geb.Kernel.Const.sub
          (x4).1
          (_root_.Geb.Kernel.leaf 1);
        (x5,
          ((if (_root_.Geb.Kernel.Const.eq x5 x1).label ≠ 0 then x2 else x3) ::
            (x4).2)))
      (_root_.GebMirror.Blake3.«Prelude.length» x0,
        ([] : _root_.List _root_.Geb.Kernel.Tree))
      x0).2

def «Blake3.range8» :=
  _root_.Geb.Kernel.Const.children
    (_root_.Geb.Kernel.mk 0 [_root_.Geb.Kernel.leaf 0,
      _root_.Geb.Kernel.leaf 1,
      _root_.Geb.Kernel.leaf 2,
      _root_.Geb.Kernel.leaf 3,
      _root_.Geb.Kernel.leaf 4,
      _root_.Geb.Kernel.leaf 5,
      _root_.Geb.Kernel.leaf 6,
      _root_.Geb.Kernel.leaf 7])

def «Blake3.range16» :=
  _root_.GebMirror.Blake3.«Prelude.append»
    _root_.GebMirror.Blake3.«Blake3.range8»
    (_root_.Geb.Kernel.Const.children
      (_root_.Geb.Kernel.mk 0 [_root_.Geb.Kernel.leaf 8,
        _root_.Geb.Kernel.leaf 9,
        _root_.Geb.Kernel.leaf 10,
        _root_.Geb.Kernel.leaf 11,
        _root_.Geb.Kernel.leaf 12,
        _root_.Geb.Kernel.leaf 13,
        _root_.Geb.Kernel.leaf 14,
        _root_.Geb.Kernel.leaf 15]))

def «Blake3.take8» :=
  fun (x0 : _root_.List _root_.Geb.Kernel.Tree) =>
    _root_.GebMirror.Blake3.«Blake3.pick» x0 _root_.GebMirror.Blake3.«Blake3.range8»

def «Blake3.iv» :=
  _root_.Geb.Kernel.Const.children
    (_root_.Geb.Kernel.mk 0 [_root_.Geb.Kernel.leaf 1779033703,
      _root_.Geb.Kernel.leaf 3144134277,
      _root_.Geb.Kernel.leaf 1013904242,
      _root_.Geb.Kernel.leaf 2773480762,
      _root_.Geb.Kernel.leaf 1359893119,
      _root_.Geb.Kernel.leaf 2600822924,
      _root_.Geb.Kernel.leaf 528734635,
      _root_.Geb.Kernel.leaf 1541459225])

def «Blake3.msgPermutation» :=
  _root_.Geb.Kernel.Const.children
    (_root_.Geb.Kernel.mk 0 [_root_.Geb.Kernel.leaf 2,
      _root_.Geb.Kernel.leaf 6,
      _root_.Geb.Kernel.leaf 3,
      _root_.Geb.Kernel.leaf 10,
      _root_.Geb.Kernel.leaf 7,
      _root_.Geb.Kernel.leaf 0,
      _root_.Geb.Kernel.leaf 4,
      _root_.Geb.Kernel.leaf 13,
      _root_.Geb.Kernel.leaf 1,
      _root_.Geb.Kernel.leaf 11,
      _root_.Geb.Kernel.leaf 12,
      _root_.Geb.Kernel.leaf 5,
      _root_.Geb.Kernel.leaf 9,
      _root_.Geb.Kernel.leaf 14,
      _root_.Geb.Kernel.leaf 15,
      _root_.Geb.Kernel.leaf 8])

def «Blake3.g» :=
  fun (x0 : _root_.List _root_.Geb.Kernel.Tree)
    (x1 : _root_.Geb.Kernel.Tree)
    (x2 : _root_.Geb.Kernel.Tree)
    (x3 : _root_.Geb.Kernel.Tree)
    (x4 : _root_.Geb.Kernel.Tree)
    (x5 : _root_.Geb.Kernel.Tree)
    (x6 : _root_.Geb.Kernel.Tree) =>
    let x7 : _root_.Geb.Kernel.Tree := _root_.GebMirror.Blake3.«Blake3.addw»
      (_root_.GebMirror.Blake3.«Blake3.addw»
        (_root_.GebMirror.Blake3.«Prelude.at» x0 x1)
        (_root_.GebMirror.Blake3.«Prelude.at» x0 x2))
      x5;
    let x8 : _root_.Geb.Kernel.Tree := _root_.GebMirror.Blake3.«Blake3.rotr»
      (_root_.GebMirror.Blake3.«Blake3.xor» (_root_.GebMirror.Blake3.«Prelude.at» x0 x4) x7)
      (_root_.Geb.Kernel.leaf 65536)
      (_root_.Geb.Kernel.leaf 65536);
    let x9 : _root_.Geb.Kernel.Tree := _root_.GebMirror.Blake3.«Blake3.addw»
      (_root_.GebMirror.Blake3.«Prelude.at» x0 x3)
      x8;
    let x10 : _root_.Geb.Kernel.Tree := _root_.GebMirror.Blake3.«Blake3.rotr»
      (_root_.GebMirror.Blake3.«Blake3.xor» (_root_.GebMirror.Blake3.«Prelude.at» x0 x2) x9)
      (_root_.Geb.Kernel.leaf 4096)
      (_root_.Geb.Kernel.leaf 1048576);
    let x11 : _root_.Geb.Kernel.Tree := _root_.GebMirror.Blake3.«Blake3.addw»
      (_root_.GebMirror.Blake3.«Blake3.addw» x7 x10)
      x6;
    let x12 : _root_.Geb.Kernel.Tree := _root_.GebMirror.Blake3.«Blake3.rotr»
      (_root_.GebMirror.Blake3.«Blake3.xor» x8 x11)
      (_root_.Geb.Kernel.leaf 256)
      (_root_.Geb.Kernel.leaf 16777216);
    let x13 : _root_.Geb.Kernel.Tree := _root_.GebMirror.Blake3.«Blake3.addw»
      x9
      x12;
    let x14 : _root_.Geb.Kernel.Tree := _root_.GebMirror.Blake3.«Blake3.rotr»
      (_root_.GebMirror.Blake3.«Blake3.xor» x10 x13)
      (_root_.Geb.Kernel.leaf 128)
      (_root_.Geb.Kernel.leaf 33554432);
    _root_.GebMirror.Blake3.«Blake3.put»
      (_root_.GebMirror.Blake3.«Blake3.put»
        (_root_.GebMirror.Blake3.«Blake3.put»
          (_root_.GebMirror.Blake3.«Blake3.put» x0 x1 x11)
          x2
          x14)
        x3
        x13)
      x4
      x12

def «Blake3.round» :=
  fun (x0 : _root_.List _root_.Geb.Kernel.Tree)
    (x1 : _root_.List _root_.Geb.Kernel.Tree) =>
    let x2 : _root_.List
      _root_.Geb.Kernel.Tree := _root_.GebMirror.Blake3.«Blake3.g»
      x0
      (_root_.Geb.Kernel.leaf 0)
      (_root_.Geb.Kernel.leaf 4)
      (_root_.Geb.Kernel.leaf 8)
      (_root_.Geb.Kernel.leaf 12)
      (_root_.GebMirror.Blake3.«Prelude.at» x1 (_root_.Geb.Kernel.leaf 0))
      (_root_.GebMirror.Blake3.«Prelude.at» x1 (_root_.Geb.Kernel.leaf 1));
    let x3 : _root_.List
      _root_.Geb.Kernel.Tree := _root_.GebMirror.Blake3.«Blake3.g»
      x2
      (_root_.Geb.Kernel.leaf 1)
      (_root_.Geb.Kernel.leaf 5)
      (_root_.Geb.Kernel.leaf 9)
      (_root_.Geb.Kernel.leaf 13)
      (_root_.GebMirror.Blake3.«Prelude.at» x1 (_root_.Geb.Kernel.leaf 2))
      (_root_.GebMirror.Blake3.«Prelude.at» x1 (_root_.Geb.Kernel.leaf 3));
    let x4 : _root_.List
      _root_.Geb.Kernel.Tree := _root_.GebMirror.Blake3.«Blake3.g»
      x3
      (_root_.Geb.Kernel.leaf 2)
      (_root_.Geb.Kernel.leaf 6)
      (_root_.Geb.Kernel.leaf 10)
      (_root_.Geb.Kernel.leaf 14)
      (_root_.GebMirror.Blake3.«Prelude.at» x1 (_root_.Geb.Kernel.leaf 4))
      (_root_.GebMirror.Blake3.«Prelude.at» x1 (_root_.Geb.Kernel.leaf 5));
    let x5 : _root_.List
      _root_.Geb.Kernel.Tree := _root_.GebMirror.Blake3.«Blake3.g»
      x4
      (_root_.Geb.Kernel.leaf 3)
      (_root_.Geb.Kernel.leaf 7)
      (_root_.Geb.Kernel.leaf 11)
      (_root_.Geb.Kernel.leaf 15)
      (_root_.GebMirror.Blake3.«Prelude.at» x1 (_root_.Geb.Kernel.leaf 6))
      (_root_.GebMirror.Blake3.«Prelude.at» x1 (_root_.Geb.Kernel.leaf 7));
    let x6 : _root_.List
      _root_.Geb.Kernel.Tree := _root_.GebMirror.Blake3.«Blake3.g»
      x5
      (_root_.Geb.Kernel.leaf 0)
      (_root_.Geb.Kernel.leaf 5)
      (_root_.Geb.Kernel.leaf 10)
      (_root_.Geb.Kernel.leaf 15)
      (_root_.GebMirror.Blake3.«Prelude.at» x1 (_root_.Geb.Kernel.leaf 8))
      (_root_.GebMirror.Blake3.«Prelude.at» x1 (_root_.Geb.Kernel.leaf 9));
    let x7 : _root_.List
      _root_.Geb.Kernel.Tree := _root_.GebMirror.Blake3.«Blake3.g»
      x6
      (_root_.Geb.Kernel.leaf 1)
      (_root_.Geb.Kernel.leaf 6)
      (_root_.Geb.Kernel.leaf 11)
      (_root_.Geb.Kernel.leaf 12)
      (_root_.GebMirror.Blake3.«Prelude.at» x1 (_root_.Geb.Kernel.leaf 10))
      (_root_.GebMirror.Blake3.«Prelude.at» x1 (_root_.Geb.Kernel.leaf 11));
    let x8 : _root_.List
      _root_.Geb.Kernel.Tree := _root_.GebMirror.Blake3.«Blake3.g»
      x7
      (_root_.Geb.Kernel.leaf 2)
      (_root_.Geb.Kernel.leaf 7)
      (_root_.Geb.Kernel.leaf 8)
      (_root_.Geb.Kernel.leaf 13)
      (_root_.GebMirror.Blake3.«Prelude.at» x1 (_root_.Geb.Kernel.leaf 12))
      (_root_.GebMirror.Blake3.«Prelude.at» x1 (_root_.Geb.Kernel.leaf 13));
    _root_.GebMirror.Blake3.«Blake3.g»
      x8
      (_root_.Geb.Kernel.leaf 3)
      (_root_.Geb.Kernel.leaf 4)
      (_root_.Geb.Kernel.leaf 9)
      (_root_.Geb.Kernel.leaf 14)
      (_root_.GebMirror.Blake3.«Prelude.at» x1 (_root_.Geb.Kernel.leaf 14))
      (_root_.GebMirror.Blake3.«Prelude.at» x1 (_root_.Geb.Kernel.leaf 15))

def «Blake3.compress» :=
  fun (x0 : _root_.List _root_.Geb.Kernel.Tree)
    (x1 : _root_.List _root_.Geb.Kernel.Tree)
    (x2 : _root_.Geb.Kernel.Tree)
    (x3 : _root_.Geb.Kernel.Tree)
    (x4 : _root_.Geb.Kernel.Tree) =>
    let x5 : _root_.List
      _root_.Geb.Kernel.Tree := (_root_.Geb.Kernel.Const.iter
      (α := _root_.List _root_.Geb.Kernel.Tree ×
        _root_.List _root_.Geb.Kernel.Tree)
      (fun (x5 : _root_.List _root_.Geb.Kernel.Tree ×
           _root_.List _root_.Geb.Kernel.Tree) =>
        (_root_.GebMirror.Blake3.«Blake3.round» (x5).1 (x5).2,
          _root_.GebMirror.Blake3.«Blake3.pick»
            (x5).2
            _root_.GebMirror.Blake3.«Blake3.msgPermutation»))
      (_root_.GebMirror.Blake3.«Prelude.append»
        x0
        (_root_.GebMirror.Blake3.«Prelude.append»
          (_root_.GebMirror.Blake3.«Blake3.pick»
            _root_.GebMirror.Blake3.«Blake3.iv»
            (_root_.Geb.Kernel.Const.children
              (_root_.Geb.Kernel.mk 0 [_root_.Geb.Kernel.leaf 0,
                _root_.Geb.Kernel.leaf 1,
                _root_.Geb.Kernel.leaf 2,
                _root_.Geb.Kernel.leaf 3])))
          ((_root_.Geb.Kernel.Const.mod
            x2
            (_root_.Geb.Kernel.leaf 4294967296)) ::
            ((_root_.Geb.Kernel.Const.div
              x2
              (_root_.Geb.Kernel.leaf 4294967296)) ::
              (x3 :: (_root_.GebMirror.Blake3.«Prelude.single» x4))))),
        x1)
      (_root_.Geb.Kernel.leaf 7)).1;
    _root_.GebMirror.Blake3.«Prelude.append»
      (_root_.Geb.Kernel.Const.foldr
        (α := _root_.Geb.Kernel.Tree)
        (β := _root_.List _root_.Geb.Kernel.Tree)
        (fun (x6 : _root_.Geb.Kernel.Tree)
           (x7 : _root_.List _root_.Geb.Kernel.Tree) =>
          ((_root_.GebMirror.Blake3.«Blake3.xor»
            (_root_.GebMirror.Blake3.«Prelude.at» x5 x6)
            (_root_.GebMirror.Blake3.«Prelude.at»
              x5
              (_root_.Geb.Kernel.Const.add x6 (_root_.Geb.Kernel.leaf 8)))) ::
            x7))
        ([] : _root_.List _root_.Geb.Kernel.Tree)
        _root_.GebMirror.Blake3.«Blake3.range8»)
      (_root_.Geb.Kernel.Const.foldr
        (α := _root_.Geb.Kernel.Tree)
        (β := _root_.List _root_.Geb.Kernel.Tree)
        (fun (x6 : _root_.Geb.Kernel.Tree)
           (x7 : _root_.List _root_.Geb.Kernel.Tree) =>
          ((_root_.GebMirror.Blake3.«Blake3.xor»
            (_root_.GebMirror.Blake3.«Prelude.at»
              x5
              (_root_.Geb.Kernel.Const.add x6 (_root_.Geb.Kernel.leaf 8)))
            (_root_.GebMirror.Blake3.«Prelude.at» x0 x6)) ::
            x7))
        ([] : _root_.List _root_.Geb.Kernel.Tree)
        _root_.GebMirror.Blake3.«Blake3.range8»)

def «Blake3.words» :=
  fun (x0 : _root_.List _root_.Geb.Kernel.Tree) =>
    _root_.Geb.Kernel.Const.foldr
      (α := _root_.Geb.Kernel.Tree)
      (β := _root_.List _root_.Geb.Kernel.Tree)
      (fun (x1 : _root_.Geb.Kernel.Tree)
         (x2 : _root_.List _root_.Geb.Kernel.Tree) =>
        ((_root_.Geb.Kernel.Const.foldr
          (α := _root_.Geb.Kernel.Tree)
          (β := _root_.Geb.Kernel.Tree)
          (fun (x3 : _root_.Geb.Kernel.Tree) (x4 : _root_.Geb.Kernel.Tree) =>
            _root_.Geb.Kernel.Const.add
              (_root_.Geb.Kernel.Const.mul x4 (_root_.Geb.Kernel.leaf 256))
              (_root_.GebMirror.Blake3.«Prelude.at»
                x0
                (_root_.Geb.Kernel.Const.add
                  (_root_.Geb.Kernel.Const.mul (_root_.Geb.Kernel.leaf 4) x1)
                  x3)))
          (_root_.Geb.Kernel.leaf 0)
          (_root_.Geb.Kernel.Const.children
            (_root_.Geb.Kernel.mk 0 [_root_.Geb.Kernel.leaf 0,
              _root_.Geb.Kernel.leaf 1,
              _root_.Geb.Kernel.leaf 2,
              _root_.Geb.Kernel.leaf 3]))) ::
          x2))
      ([] : _root_.List _root_.Geb.Kernel.Tree)
      _root_.GebMirror.Blake3.«Blake3.range16»

def «Blake3.bytesOfWords» :=
  fun (x0 : _root_.List _root_.Geb.Kernel.Tree) =>
    _root_.Geb.Kernel.Const.foldr
      (α := _root_.Geb.Kernel.Tree)
      (β := _root_.List _root_.Geb.Kernel.Tree)
      (fun (x1 : _root_.Geb.Kernel.Tree)
         (x2 : _root_.List _root_.Geb.Kernel.Tree) =>
        _root_.GebMirror.Blake3.«Prelude.append»
          (_root_.GebMirror.Blake3.«Prelude.digitsLsb»
            (_root_.Geb.Kernel.leaf 256)
            x1
            (_root_.Geb.Kernel.leaf 4))
          x2)
      ([] : _root_.List _root_.Geb.Kernel.Tree)
      x0

def «Blake3.pieces» :=
  fun (x0 : _root_.Geb.Kernel.Tree)
    (x1 : _root_.List _root_.Geb.Kernel.Tree) =>
    let x2 : _root_.Geb.Kernel.Tree ×
      (_root_.List _root_.Geb.Kernel.Tree ×
        _root_.List
          _root_.Geb.Kernel.Tree) := _root_.Geb.Kernel.Const.foldr
      (α := _root_.Geb.Kernel.Tree)
      (β := _root_.Geb.Kernel.Tree ×
        (_root_.List _root_.Geb.Kernel.Tree ×
          _root_.List _root_.Geb.Kernel.Tree))
      (fun (x2 : _root_.Geb.Kernel.Tree)
         (x3 : _root_.Geb.Kernel.Tree ×
           (_root_.List _root_.Geb.Kernel.Tree ×
             _root_.List _root_.Geb.Kernel.Tree)) =>
        let x4 : _root_.Geb.Kernel.Tree := _root_.Geb.Kernel.Const.sub
          (x3).1
          (_root_.Geb.Kernel.leaf 1);
        let x5 : _root_.List _root_.Geb.Kernel.Tree := (x2 :: ((x3).2).1);
        if (_root_.Geb.Kernel.Const.eq
          (_root_.Geb.Kernel.Const.mod x4 x0)
          (_root_.Geb.Kernel.leaf 0)).label ≠ 0 then
          (x4,
            (([] : _root_.List _root_.Geb.Kernel.Tree),
              ((_root_.Geb.Kernel.Const.node (_root_.Geb.Kernel.leaf 0) x5) ::
                ((x3).2).2)))
        else
          (x4, (x5, ((x3).2).2)))
      (_root_.GebMirror.Blake3.«Prelude.length» x1,
        (([] : _root_.List _root_.Geb.Kernel.Tree),
          ([] : _root_.List _root_.Geb.Kernel.Tree)))
      x1;
    _root_.Geb.Kernel.Const.lcase
      (α := _root_.Geb.Kernel.Tree)
      (β := _root_.List _root_.Geb.Kernel.Tree)
      ((x2).2).2
      (_root_.GebMirror.Blake3.«Prelude.single»
        (_root_.Geb.Kernel.Const.node
          (_root_.Geb.Kernel.leaf 0)
          ([] : _root_.List _root_.Geb.Kernel.Tree)))
      (fun (x3 : _root_.Geb.Kernel.Tree)
         (x4 : _root_.List _root_.Geb.Kernel.Tree) =>
        (x3 :: x4))

def «Blake3.chainingValue» :=
  fun (x0 : _root_.List _root_.Geb.Kernel.Tree ×
      (_root_.List _root_.Geb.Kernel.Tree ×
        (_root_.Geb.Kernel.Tree ×
          (_root_.Geb.Kernel.Tree × _root_.Geb.Kernel.Tree)))) =>
    _root_.GebMirror.Blake3.«Blake3.take8»
      (_root_.GebMirror.Blake3.«Blake3.compress»
        (x0).1
        ((x0).2).1
        (((x0).2).2).1
        ((((x0).2).2).2).1
        ((((x0).2).2).2).2)

def «Blake3.chunkOutput» :=
  fun (x0 : _root_.Geb.Kernel.Tree)
    (x1 : _root_.List _root_.Geb.Kernel.Tree) =>
    let x2 : _root_.List
      _root_.Geb.Kernel.Tree := _root_.GebMirror.Blake3.«Blake3.pieces»
      (_root_.Geb.Kernel.leaf 64)
      x1;
    let x3 : _root_.Geb.Kernel.Tree := _root_.GebMirror.Blake3.«Prelude.length» x2;
    let x4 : _root_.List
      _root_.Geb.Kernel.Tree := (_root_.Geb.Kernel.Const.iter
      (α := _root_.Geb.Kernel.Tree × _root_.List _root_.Geb.Kernel.Tree)
      (fun (x4 : _root_.Geb.Kernel.Tree ×
           _root_.List _root_.Geb.Kernel.Tree) =>
        (_root_.Geb.Kernel.Const.add (x4).1 (_root_.Geb.Kernel.leaf 1),
          _root_.GebMirror.Blake3.«Blake3.take8»
            (_root_.GebMirror.Blake3.«Blake3.compress»
              (x4).2
              (_root_.GebMirror.Blake3.«Blake3.words»
                (_root_.Geb.Kernel.Const.children
                  (_root_.GebMirror.Blake3.«Prelude.at» x2 (x4).1)))
              x0
              (_root_.Geb.Kernel.leaf 64)
              (if (_root_.Geb.Kernel.Const.eq
                (x4).1
                (_root_.Geb.Kernel.leaf 0)).label ≠ 0 then
                _root_.Geb.Kernel.leaf 1
              else
                _root_.Geb.Kernel.leaf 0))))
      (_root_.Geb.Kernel.leaf 0, _root_.GebMirror.Blake3.«Blake3.iv»)
      (_root_.Geb.Kernel.Const.sub x3 (_root_.Geb.Kernel.leaf 1))).2;
    let x5 : _root_.List
      _root_.Geb.Kernel.Tree := _root_.Geb.Kernel.Const.children
      (_root_.GebMirror.Blake3.«Prelude.at»
        x2
        (_root_.Geb.Kernel.Const.sub x3 (_root_.Geb.Kernel.leaf 1)));
    (x4,
      (_root_.GebMirror.Blake3.«Blake3.words» x5,
        (x0,
          (_root_.GebMirror.Blake3.«Prelude.length» x5,
            _root_.Geb.Kernel.Const.add
              (if (_root_.Geb.Kernel.Const.eq
                x3
                (_root_.Geb.Kernel.leaf 1)).label ≠ 0 then
                _root_.Geb.Kernel.leaf 1
              else
                _root_.Geb.Kernel.leaf 0)
              (_root_.Geb.Kernel.leaf 2)))))

def «Blake3.parentOutput» :=
  fun (x0 : _root_.List _root_.Geb.Kernel.Tree)
    (x1 : _root_.List _root_.Geb.Kernel.Tree) =>
    (_root_.GebMirror.Blake3.«Blake3.iv»,
      (_root_.GebMirror.Blake3.«Prelude.append» x0 x1,
        (_root_.Geb.Kernel.leaf 0,
          (_root_.Geb.Kernel.leaf 64, _root_.Geb.Kernel.leaf 4))))

def «Blake3.push» :=
  fun (x0 : _root_.List _root_.Geb.Kernel.Tree)
    (x1 : _root_.List _root_.Geb.Kernel.Tree)
    (x2 : _root_.Geb.Kernel.Tree) =>
    let x3 : _root_.List _root_.Geb.Kernel.Tree ×
      (_root_.List _root_.Geb.Kernel.Tree ×
        _root_.Geb.Kernel.Tree) := _root_.Geb.Kernel.Const.iter
      (α := _root_.List _root_.Geb.Kernel.Tree ×
        (_root_.List _root_.Geb.Kernel.Tree × _root_.Geb.Kernel.Tree))
      (fun (x3 : _root_.List _root_.Geb.Kernel.Tree ×
           (_root_.List _root_.Geb.Kernel.Tree × _root_.Geb.Kernel.Tree)) =>
        let x4 : _root_.Geb.Kernel.Tree := ((x3).2).2;
        if (_root_.GebMirror.Blake3.«Prelude.and»
          (_root_.Geb.Kernel.Const.eq
            (_root_.Geb.Kernel.Const.mod x4 (_root_.Geb.Kernel.leaf 2))
            (_root_.Geb.Kernel.leaf 0))
          (_root_.Geb.Kernel.Const.lt
            (_root_.Geb.Kernel.leaf 0)
            x4)).label ≠ 0 then
          _root_.Geb.Kernel.Const.lcase
            (α := _root_.Geb.Kernel.Tree)
            (β := _root_.List _root_.Geb.Kernel.Tree ×
              (_root_.List _root_.Geb.Kernel.Tree × _root_.Geb.Kernel.Tree))
            (x3).1
            (([] : _root_.List _root_.Geb.Kernel.Tree),
              (((x3).2).1, _root_.Geb.Kernel.leaf 0))
            (fun (x5 : _root_.Geb.Kernel.Tree)
               (x6 : _root_.List _root_.Geb.Kernel.Tree) =>
              (x6,
                (_root_.GebMirror.Blake3.«Blake3.chainingValue»
                  (_root_.GebMirror.Blake3.«Blake3.parentOutput»
                    (_root_.Geb.Kernel.Const.children x5)
                    ((x3).2).1),
                  _root_.Geb.Kernel.Const.div x4 (_root_.Geb.Kernel.leaf 2))))
        else
          ((x3).1, (((x3).2).1, _root_.Geb.Kernel.leaf 0)))
      (x0, (x1, x2))
      (_root_.Geb.Kernel.leaf 64);
    ((_root_.Geb.Kernel.Const.node
      (_root_.Geb.Kernel.leaf 0)
      ((x3).2).1) ::
      (x3).1)

def «Blake3.blake3$geb» :=
  fun (x0 : _root_.List _root_.Geb.Kernel.Tree) =>
    let x1 : _root_.List
      _root_.Geb.Kernel.Tree := _root_.GebMirror.Blake3.«Blake3.pieces»
      (_root_.Geb.Kernel.leaf 1024)
      x0;
    let x2 : _root_.Geb.Kernel.Tree := _root_.GebMirror.Blake3.«Prelude.length» x1;
    let x3 : _root_.List
      _root_.Geb.Kernel.Tree := (_root_.Geb.Kernel.Const.iter
      (α := _root_.Geb.Kernel.Tree × _root_.List _root_.Geb.Kernel.Tree)
      (fun (x3 : _root_.Geb.Kernel.Tree ×
           _root_.List _root_.Geb.Kernel.Tree) =>
        (_root_.Geb.Kernel.Const.add (x3).1 (_root_.Geb.Kernel.leaf 1),
          _root_.GebMirror.Blake3.«Blake3.push»
            (x3).2
            (_root_.GebMirror.Blake3.«Blake3.chainingValue»
              (_root_.GebMirror.Blake3.«Blake3.chunkOutput»
                (x3).1
                (_root_.Geb.Kernel.Const.children
                  (_root_.GebMirror.Blake3.«Prelude.at» x1 (x3).1))))
            (_root_.Geb.Kernel.Const.add (x3).1 (_root_.Geb.Kernel.leaf 1))))
      (_root_.Geb.Kernel.leaf 0, ([] : _root_.List _root_.Geb.Kernel.Tree))
      (_root_.Geb.Kernel.Const.sub x2 (_root_.Geb.Kernel.leaf 1))).2;
    let x4 : _root_.List _root_.Geb.Kernel.Tree ×
      (_root_.List _root_.Geb.Kernel.Tree ×
        (_root_.Geb.Kernel.Tree ×
          (_root_.Geb.Kernel.Tree ×
            _root_.Geb.Kernel.Tree))) := _root_.Geb.Kernel.Const.foldr
      (α := _root_.Geb.Kernel.Tree)
      (β := (_root_.List _root_.Geb.Kernel.Tree ×
        (_root_.List _root_.Geb.Kernel.Tree ×
          (_root_.Geb.Kernel.Tree ×
            (_root_.Geb.Kernel.Tree × _root_.Geb.Kernel.Tree)))) →
        _root_.List _root_.Geb.Kernel.Tree ×
          (_root_.List _root_.Geb.Kernel.Tree ×
            (_root_.Geb.Kernel.Tree ×
              (_root_.Geb.Kernel.Tree × _root_.Geb.Kernel.Tree))))
      (fun (x4 : _root_.Geb.Kernel.Tree)
         (x5 : (_root_.List _root_.Geb.Kernel.Tree ×
           (_root_.List _root_.Geb.Kernel.Tree ×
             (_root_.Geb.Kernel.Tree ×
               (_root_.Geb.Kernel.Tree × _root_.Geb.Kernel.Tree)))) →
           _root_.List _root_.Geb.Kernel.Tree ×
             (_root_.List _root_.Geb.Kernel.Tree ×
               (_root_.Geb.Kernel.Tree ×
                 (_root_.Geb.Kernel.Tree × _root_.Geb.Kernel.Tree))))
         (x6 : _root_.List _root_.Geb.Kernel.Tree ×
           (_root_.List _root_.Geb.Kernel.Tree ×
             (_root_.Geb.Kernel.Tree ×
               (_root_.Geb.Kernel.Tree × _root_.Geb.Kernel.Tree)))) =>
        x5
          (_root_.GebMirror.Blake3.«Blake3.parentOutput»
            (_root_.Geb.Kernel.Const.children x4)
            (_root_.GebMirror.Blake3.«Blake3.chainingValue» x6)))
      (fun (x4 : _root_.List _root_.Geb.Kernel.Tree ×
           (_root_.List _root_.Geb.Kernel.Tree ×
             (_root_.Geb.Kernel.Tree ×
               (_root_.Geb.Kernel.Tree × _root_.Geb.Kernel.Tree)))) =>
        x4)
      x3
      (_root_.GebMirror.Blake3.«Blake3.chunkOutput»
        (_root_.Geb.Kernel.Const.sub x2 (_root_.Geb.Kernel.leaf 1))
        (_root_.Geb.Kernel.Const.children
          (_root_.GebMirror.Blake3.«Prelude.at»
            x1
            (_root_.Geb.Kernel.Const.sub x2 (_root_.Geb.Kernel.leaf 1)))));
    _root_.GebMirror.Blake3.«Blake3.bytesOfWords»
      (_root_.GebMirror.Blake3.«Blake3.take8»
        (_root_.GebMirror.Blake3.«Blake3.compress»
          (x4).1
          ((x4).2).1
          (((x4).2).2).1
          ((((x4).2).2).2).1
          (_root_.Geb.Kernel.Const.add
            ((((x4).2).2).2).2
            (_root_.Geb.Kernel.leaf 8))))

def «Blake3.blake3$accel» : type_of% «Blake3.blake3$geb» :=
  _root_.Geb.Blake3.Accelerate.hashRun «Blake3.blake3$geb»

@[implemented_by «Blake3.blake3$accel»]
def «Blake3.blake3» :=
  fun (x0 : _root_.List _root_.Geb.Kernel.Tree) =>
    let x1 : _root_.List
      _root_.Geb.Kernel.Tree := _root_.GebMirror.Blake3.«Blake3.pieces»
      (_root_.Geb.Kernel.leaf 1024)
      x0;
    let x2 : _root_.Geb.Kernel.Tree := _root_.GebMirror.Blake3.«Prelude.length» x1;
    let x3 : _root_.List
      _root_.Geb.Kernel.Tree := (_root_.Geb.Kernel.Const.iter
      (α := _root_.Geb.Kernel.Tree × _root_.List _root_.Geb.Kernel.Tree)
      (fun (x3 : _root_.Geb.Kernel.Tree ×
           _root_.List _root_.Geb.Kernel.Tree) =>
        (_root_.Geb.Kernel.Const.add (x3).1 (_root_.Geb.Kernel.leaf 1),
          _root_.GebMirror.Blake3.«Blake3.push»
            (x3).2
            (_root_.GebMirror.Blake3.«Blake3.chainingValue»
              (_root_.GebMirror.Blake3.«Blake3.chunkOutput»
                (x3).1
                (_root_.Geb.Kernel.Const.children
                  (_root_.GebMirror.Blake3.«Prelude.at» x1 (x3).1))))
            (_root_.Geb.Kernel.Const.add (x3).1 (_root_.Geb.Kernel.leaf 1))))
      (_root_.Geb.Kernel.leaf 0, ([] : _root_.List _root_.Geb.Kernel.Tree))
      (_root_.Geb.Kernel.Const.sub x2 (_root_.Geb.Kernel.leaf 1))).2;
    let x4 : _root_.List _root_.Geb.Kernel.Tree ×
      (_root_.List _root_.Geb.Kernel.Tree ×
        (_root_.Geb.Kernel.Tree ×
          (_root_.Geb.Kernel.Tree ×
            _root_.Geb.Kernel.Tree))) := _root_.Geb.Kernel.Const.foldr
      (α := _root_.Geb.Kernel.Tree)
      (β := (_root_.List _root_.Geb.Kernel.Tree ×
        (_root_.List _root_.Geb.Kernel.Tree ×
          (_root_.Geb.Kernel.Tree ×
            (_root_.Geb.Kernel.Tree × _root_.Geb.Kernel.Tree)))) →
        _root_.List _root_.Geb.Kernel.Tree ×
          (_root_.List _root_.Geb.Kernel.Tree ×
            (_root_.Geb.Kernel.Tree ×
              (_root_.Geb.Kernel.Tree × _root_.Geb.Kernel.Tree))))
      (fun (x4 : _root_.Geb.Kernel.Tree)
         (x5 : (_root_.List _root_.Geb.Kernel.Tree ×
           (_root_.List _root_.Geb.Kernel.Tree ×
             (_root_.Geb.Kernel.Tree ×
               (_root_.Geb.Kernel.Tree × _root_.Geb.Kernel.Tree)))) →
           _root_.List _root_.Geb.Kernel.Tree ×
             (_root_.List _root_.Geb.Kernel.Tree ×
               (_root_.Geb.Kernel.Tree ×
                 (_root_.Geb.Kernel.Tree × _root_.Geb.Kernel.Tree))))
         (x6 : _root_.List _root_.Geb.Kernel.Tree ×
           (_root_.List _root_.Geb.Kernel.Tree ×
             (_root_.Geb.Kernel.Tree ×
               (_root_.Geb.Kernel.Tree × _root_.Geb.Kernel.Tree)))) =>
        x5
          (_root_.GebMirror.Blake3.«Blake3.parentOutput»
            (_root_.Geb.Kernel.Const.children x4)
            (_root_.GebMirror.Blake3.«Blake3.chainingValue» x6)))
      (fun (x4 : _root_.List _root_.Geb.Kernel.Tree ×
           (_root_.List _root_.Geb.Kernel.Tree ×
             (_root_.Geb.Kernel.Tree ×
               (_root_.Geb.Kernel.Tree × _root_.Geb.Kernel.Tree)))) =>
        x4)
      x3
      (_root_.GebMirror.Blake3.«Blake3.chunkOutput»
        (_root_.Geb.Kernel.Const.sub x2 (_root_.Geb.Kernel.leaf 1))
        (_root_.Geb.Kernel.Const.children
          (_root_.GebMirror.Blake3.«Prelude.at»
            x1
            (_root_.Geb.Kernel.Const.sub x2 (_root_.Geb.Kernel.leaf 1)))));
    _root_.GebMirror.Blake3.«Blake3.bytesOfWords»
      (_root_.GebMirror.Blake3.«Blake3.take8»
        (_root_.GebMirror.Blake3.«Blake3.compress»
          (x4).1
          ((x4).2).1
          (((x4).2).2).1
          ((((x4).2).2).2).1
          (_root_.Geb.Kernel.Const.add
            ((((x4).2).2).2).2
            (_root_.Geb.Kernel.leaf 8))))

end GebMirror.Blake3

end
