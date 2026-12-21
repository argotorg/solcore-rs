pragma solcore;
function noInit() returns (()) { let u: comptime<()>; return u; }

enum Marker { Only }
function noMarker() returns (Marker) { let m: comptime<Marker>; return m; }
