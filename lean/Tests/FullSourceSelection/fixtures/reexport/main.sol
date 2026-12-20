pragma solcore;
import {Flag, Box} from via;
function entry(x:word) returns(bool) { return Flag.flag(Box.Wrap(x)); }
