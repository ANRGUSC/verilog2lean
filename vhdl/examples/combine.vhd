library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
entity combine is
  port (a, b : in unsigned(7 downto 0);
        y : out unsigned(7 downto 0));
end entity;
architecture rtl of combine is
begin
  y <= ((a + b) xor (a - b));
end architecture;
