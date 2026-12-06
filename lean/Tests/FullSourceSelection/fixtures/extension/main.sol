pragma solcore;
import {Flag, Probe} from base;
enum Box { Wrap(word) }
impl Flag<Box> { function flag(x:Box) returns(bool) { return true; } }
function entry(x:word) returns(bool) { return Probe.probe(Box.Wrap(x)); }
