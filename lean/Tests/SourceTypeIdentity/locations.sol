pragma solcore;
import * as S from std;
enum array<t> { array(word) }
enum arraySlice<t> { arraySlice(word) }
enum memref<t> { memref(word) }
enum calldata<t> { calldata(word) }
enum returndata<t> { returndata(word) }
enum DynArray<t> {}
type A(t) = S.array<t>;
type V(t) = S.arraySlice<t>;
type M(t) = S.memref<t>;
type C(t) = S.calldata<t>;
type R(t) = S.returndata<t>;
type D(t) = S.DynArray<t>;
function localArray(x: array<word>) returns (array<word>) { return x; }
function localSlice(x: arraySlice<word>) returns (arraySlice<word>) { return x; }
function localRef(x: memref<word>) returns (memref<word>) { return x; }
function localCalldata(x: calldata<word>) returns (calldata<word>) { return x; }
function localReturndata(x: returndata<word>) returns (returndata<word>) { return x; }
function localDynamic(x: DynArray<word>) returns (DynArray<word>) { return x; }
function stdArray(x: A<word>) returns (A<word>) { return x; }
function stdSlice(x: V<word>) returns (V<word>) { return x; }
function stdRef(x: M<word>) returns (M<word>) { return x; }
function stdCalldata(x: C<word>) returns (C<word>) { return x; }
function stdReturndata(x: R<word>) returns (R<word>) { return x; }
function stdDynamic(x: D<word>) returns (D<word>) { return x; }
