pragma solcore;
import { string, strlenLit, concatLit, keccakLit, keccakWordLit, revertLit, memory, Error } from std;

function raw() returns (string) { return "1234567890123456789012345678901é🙂"; }
function joined() returns (string) { return concatLit("é", "🙂"); }
function length() returns (word) { return strlenLit("é🙂"); }
function hash() returns (word) { return keccakLit("é🙂"); }
function indirect() returns (word) { let f = keccakWordLit; return f(42); }
function joinedValue() returns (string) { let f = concatLit; return f("é", "🙂"); }
function lengthValue() returns (word) { let f = strlenLit; return f("é🙂"); }
function hashValue() returns (word) { let f = keccakLit; return f("é🙂"); }
function wordDirect() returns (word) { return keccakWordLit(42); }
function allocated() returns (memory<string>) { return "é🙂"; }
function errorLiteral() returns (Error) { return "é🙂"; }
function explicitRaw() returns (string) { return Str.fromString("é🙂"); }
function explicitMemory() returns (memory<string>) { return Str.fromString("é🙂"); }
function explicitError() returns (Error) { return Str.fromString("é🙂"); }
function fail() returns (()) { return revertLit("0123456789abcdefghijklmnopqrstuvABCDEFGHIJKLMNOPQRSTU0123456789wxyzABCDEFGHIJKLMNOPQRSTUVWXYZ01🙂"); }
function failValue() returns (()) { let f = revertLit; return f("0123456789abcdefghijklmnopqrstuvABCDEFGHIJKLMNOPQRSTU0123456789wxyzABCDEFGHIJKLMNOPQRSTUVWXYZ01🙂"); }
