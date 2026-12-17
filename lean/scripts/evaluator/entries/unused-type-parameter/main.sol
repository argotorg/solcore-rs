pragma solcore;

// A written `main` with a type parameter that its type leaves open. solcore-rs compiles the
// runtime to one call of the empty body, so every call stops.
contract C {
    function main<t>() {}
}
